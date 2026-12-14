//! Browser/Node bridge to the Rust client (`client/src`). One export, `call`, takes a JSON request
//! `{op, ...}` and returns JSON: instructions as `{programId, keys, data(base64)}`, keys base58,
//! every u64 as a decimal string. Account resolution follows `client/tests/common/mod.rs`.

use base64::{engine::general_purpose::STANDARD as B64, Engine};
use serde_json::{json, Value};
use solana_instruction::Instruction;
use solana_pubkey::Pubkey;
use szrlean_client as c;
use szrlean_client::instruction as ci;
use szrlean_client::ix::{PoolAssetInit, SwapStep};
use szrlean_client::state::{self as st, PoolState};

type R<T> = Result<T, String>;

const SYSTEM: Pubkey = Pubkey::from_str_const("11111111111111111111111111111111");
const TOKEN: Pubkey = Pubkey::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022: Pubkey = Pubkey::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const ATA: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

// ---------------------------------------------------------------- wasm ABI

#[no_mangle]
pub extern "C" fn alloc(len: usize) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(len);
    let p = v.as_mut_ptr();
    std::mem::forget(v);
    p
}

/// # Safety
/// `ptr`/`len` must come from `alloc` (input) or `call` (output).
#[no_mangle]
pub unsafe extern "C" fn free(ptr: *mut u8, len: usize) {
    drop(Vec::from_raw_parts(ptr, len, len));
}

/// # Safety
/// `ptr` must come from `alloc(len)` and hold `len` bytes of UTF-8 JSON; it is consumed.
/// Returns `(out_ptr << 32) | out_len`; free the output with `free`.
#[no_mangle]
pub unsafe extern "C" fn call(ptr: *mut u8, len: usize) -> u64 {
    let input = Vec::from_raw_parts(ptr, len, len);
    let out = std::str::from_utf8(&input)
        .map_err(|e| e.to_string())
        .and_then(|s| serde_json::from_str::<Value>(s).map_err(|e| e.to_string()))
        .and_then(|v| dispatch(&v));
    let text = match out {
        Ok(v) => json!({ "ok": v }),
        Err(e) => json!({ "error": e }),
    }
    .to_string();
    let mut bytes = text.into_bytes();
    bytes.shrink_to_fit();
    let (p, n) = (bytes.as_mut_ptr(), bytes.len());
    std::mem::forget(bytes);
    ((p as u64) << 32) | n as u64
}

// ---------------------------------------------------------------- JSON helpers

fn get<'a>(v: &'a Value, k: &str) -> R<&'a Value> {
    v.get(k).filter(|x| !x.is_null()).ok_or_else(|| format!("missing `{k}`"))
}
fn pk(v: &Value, k: &str) -> R<Pubkey> {
    get(v, k)?.as_str().ok_or(format!("`{k}` must be a string"))?.parse().map_err(|_| format!("`{k}` is not a public key"))
}
fn opk(v: &Value, k: &str) -> R<Option<Pubkey>> {
    if v.get(k).is_none_or(Value::is_null) { Ok(None) } else { pk(v, k).map(Some) }
}
fn num(x: &Value, k: &str) -> R<u64> {
    match x {
        Value::String(s) => s.parse().map_err(|_| format!("`{k}` is not a u64")),
        Value::Number(n) => n.as_u64().ok_or(format!("`{k}` is not a u64")),
        _ => Err(format!("`{k}` must be a u64")),
    }
}
fn u(v: &Value, k: &str) -> R<u64> {
    num(get(v, k)?, k)
}
fn ou(v: &Value, k: &str, d: u64) -> R<u64> {
    if v.get(k).is_none_or(Value::is_null) { Ok(d) } else { u(v, k) }
}
fn u64s(v: &Value, k: &str) -> R<Vec<u64>> {
    get(v, k)?.as_array().ok_or(format!("`{k}` must be an array"))?.iter().map(|x| num(x, k)).collect()
}
fn flag(v: &Value, k: &str) -> bool {
    v.get(k).and_then(Value::as_bool).unwrap_or(false)
}
fn text<'a>(v: &'a Value, k: &str) -> R<&'a str> {
    get(v, k)?.as_str().ok_or(format!("`{k}` must be a string"))
}
fn bytes(v: &Value, k: &str) -> R<Vec<u8>> {
    B64.decode(text(v, k)?).map_err(|_| format!("`{k}` is not base64"))
}
fn s(k: &Pubkey) -> String {
    k.to_string()
}
fn ix_json(ix: Instruction) -> Value {
    json!({
        "programId": s(&ix.program_id),
        "keys": ix.accounts.iter().map(|m| json!({"pubkey": s(&m.pubkey), "isSigner": m.is_signer, "isWritable": m.is_writable})).collect::<Vec<_>>(),
        "data": B64.encode(&ix.data),
    })
}
fn ixs(list: impl IntoIterator<Item = Instruction>) -> Value {
    Value::Array(list.into_iter().map(ix_json).collect())
}
fn be<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}
/// Q128 little-endian bytes as a big-endian hex string (for JS `BigInt('0x' + hex)`).
fn q128(b: &[u8; 32]) -> String {
    b.iter().rev().map(|x| format!("{x:02x}")).collect()
}

// ---------------------------------------------------------------- pools

struct Pool {
    key: Pubkey,
    st: PoolState,
}

fn pool_at(v: &Value, key_field: &str, data_field: &str) -> R<Pool> {
    let st = st::decode_pool(&bytes(v, data_field)?).map_err(be)?;
    Ok(Pool { key: pk(v, key_field)?, st })
}
fn pool(v: &Value) -> R<Pool> {
    pool_at(v, "pool", "poolData")
}
/// `inner: [{address, data}]`, the pool's inner Pool accounts (needed for nested fee slots).
fn inner(v: &Value) -> R<Vec<(Pubkey, PoolState)>> {
    match v.get("inner").and_then(Value::as_array) {
        None => Ok(vec![]),
        Some(list) => list.iter().map(|x| Ok((pk(x, "address")?, st::decode_pool(&bytes(x, "data")?).map_err(be)?))).collect(),
    }
}
fn refs(list: &[(Pubkey, PoolState)]) -> Vec<(Pubkey, &PoolState)> {
    list.iter().map(|(k, p)| (*k, p)).collect()
}

impl Pool {
    fn tokens(&self) -> &[st::PoolTokenState] {
        &self.st.tokens[..self.st.token_count]
    }
    fn inner_pools(&self) -> Vec<Pubkey> {
        self.tokens().iter().filter_map(|t| t.inner_pool).collect()
    }
    fn token(&self, i: usize) -> R<&st::PoolTokenState> {
        self.tokens().get(i).ok_or(format!("token index {i} out of range"))
    }
    fn token_accounts(&self, prog: &Pubkey, owner: &Pubkey) -> Vec<ci::TokenConfigAccounts> {
        self.tokens()
            .iter()
            .map(|t| ci::TokenConfigAccounts {
                mint: t.mint,
                vault: t.vault,
                user_token_account: ata(owner, &t.mint, &t.token_program),
                token_program: t.token_program,
                asset: c::asset(prog, &t.mint).0,
                inner_pool: t.inner_pool,
            })
            .collect()
    }
    /// The user's token account and the Global vault for token `i`, as `(account, owner)`.
    fn ends(&self, prog: &Pubkey, i: usize, user: &Pubkey) -> R<((Pubkey, Pubkey), (Pubkey, Pubkey))> {
        let t = self.token(i)?;
        Ok(((ata(user, &t.mint, &t.token_program), *user), (t.vault, global(prog)?)))
    }
    fn nested(&self, prog: &Pubkey, i: usize, src: (Pubkey, Pubkey), dst: (Pubkey, Pubkey)) -> R<Option<ci::ResolvedShareTransferAccounts>> {
        let t = self.token(i)?;
        let Some(inner) = t.inner_pool else { return Ok(None) };
        Ok(Some(resolved(prog, &t.mint, &inner, src, dst)?))
    }
    fn all_nested(&self, prog: &Pubkey, user: &Pubkey, into_pool: bool) -> R<Vec<ci::ResolvedShareTransferAccounts>> {
        let mut out = vec![];
        for i in 0..self.st.token_count {
            let (u, v) = self.ends(prog, i, user)?;
            if let Some(r) = if into_pool { self.nested(prog, i, u, v)? } else { self.nested(prog, i, v, u)? } {
                out.push(r);
            }
        }
        Ok(out)
    }
    /// Fee slot `index`: (mint, token program, Global vault, nested inner pool if a share mint).
    fn fee_slot(&self, prog: &Pubkey, inner: &[(Pubkey, PoolState)], index: usize) -> R<(Pubkey, Pubkey, Pubkey, Option<Pubkey>)> {
        if index < self.st.token_count {
            let t = self.token(index)?;
            return Ok((t.mint, t.token_program, t.vault, t.inner_pool));
        }
        let mints = st::fee_tokens(&self.st, &refs(inner)).ok_or("inner pools missing or inconsistent")?;
        let mint = *mints.get(index).ok_or(format!("fee index {index} out of range"))?;
        let tp = inner
            .iter()
            .flat_map(|(_, p)| p.tokens[..p.token_count].iter())
            .find(|t| t.mint == mint)
            .ok_or("fee mint not found in inner pools")?
            .token_program;
        Ok((mint, tp, ata(&global(prog)?, &mint, &tp), None))
    }
}

fn global(prog: &Pubkey) -> R<Pubkey> {
    c::global(prog).map_err(|_| "this program id does not give an off-curve Global PDA".into())
}
fn ata(owner: &Pubkey, mint: &Pubkey, token_program: &Pubkey) -> Pubkey {
    c::associated_token(&ATA, owner, token_program, mint).0
}
fn resolved(prog: &Pubkey, mint: &Pubkey, inner: &Pubkey, src: (Pubkey, Pubkey), dst: (Pubkey, Pubkey)) -> R<ci::ResolvedShareTransferAccounts> {
    Ok(ci::ResolvedShareTransferAccounts {
        inner_pool: *inner,
        transfer: ci::HookTransferAccounts::for_endpoints(
            prog,
            mint,
            inner,
            ci::TokenAccountEndpoint { token_account: src.0, owner: src.1 },
            ci::TokenAccountEndpoint { token_account: dst.0, owner: dst.1 },
        )
        .map_err(be)?,
    })
}

fn pool_json(p: &Pool, inner: &[(Pubkey, PoolState)]) -> Value {
    let x = &p.st;
    json!({
        "address": s(&p.key), "id": x.id.to_string(), "started": x.started, "tokenCount": x.token_count,
        "feeCount": x.fee_count, "supply": x.supply.to_string(), "shareMint": s(&x.share_mint),
        "authority": s(&x.authority), "creator": s(&x.creator), "swapFee": x.swap_fee.to_string(),
        "shareDecimals": x.share_decimals, "innerPoolCount": x.inner_pool_count,
        "hookProgram": x.hook_program.as_ref().map(s), "hookFlags": x.hook_flags,
        "innerPools": p.inner_pools().iter().map(s).collect::<Vec<_>>(),
        "tokens": p.tokens().iter().map(|t| json!({
            "mint": s(&t.mint), "tokenProgram": s(&t.token_program), "vault": s(&t.vault),
            "weight": t.weight.to_string(), "decimals": t.decimals, "reserve": t.reserve.to_string(),
            "holderFeesOwed": t.holder_fees_owed.to_string(), "protocolOwed": t.protocol_owed.to_string(),
            "donationAmount": t.donation_amount.to_string(), "donationEnd": t.donation_end.to_string(),
            "innerPool": t.inner_pool.as_ref().map(s),
        })).collect::<Vec<_>>(),
        "protocolOwedByFeeToken": x.protocol_owed_by_fee_token.iter().map(u64::to_string).collect::<Vec<_>>(),
        "feeTokens": st::fee_tokens(x, &refs(inner)).map(|m| m.iter().map(s).collect::<Vec<_>>()),
    })
}

// ---------------------------------------------------------------- staking records (no decoder in state.rs)

fn u64_at(d: &[u8], o: usize) -> R<u64> {
    Ok(u64::from_le_bytes(d.get(o..o + 8).ok_or("short account")?.try_into().unwrap()))
}
fn key_at(d: &[u8], o: usize) -> R<Pubkey> {
    Ok(Pubkey::new_from_array(d.get(o..o + 32).ok_or("short account")?.try_into().unwrap()))
}
fn q_at(d: &[u8], o: usize) -> R<String> {
    Ok(q128(d.get(o..o + 32).ok_or("short account")?.try_into().unwrap()))
}
/// StakePool (752 bytes), `docs/account-layout.md`.
fn decode_stake_pool(d: &[u8]) -> R<Value> {
    if d.len() != 752 { return Err("not a stake pool".into()) }
    Ok(json!({
        "stakedLiquidity": u64_at(d, 8)?.to_string(), "pool": s(&key_at(d, 16)?), "venue": s(&key_at(d, 48)?),
        "accPerLiquidity": (0..16).map(|i| q_at(d, 80 + 32 * i)).collect::<R<Vec<_>>>()?,
        "ammPool": s(&key_at(d, 592)?),
        "reserved": (0..16).map(|i| u64_at(d, 624 + 8 * i).map(|x| x.to_string())).collect::<R<Vec<_>>>()?,
    }))
}
/// Staker (784 bytes): the Holder layout plus position, liquidity and NFT mint.
fn decode_staker(d: &[u8]) -> R<Value> {
    if d.len() != 784 { return Err("not a staker record".into()) }
    let n = d[1] as usize;
    Ok(json!({
        "stakePool": s(&key_at(d, 8)?), "owner": s(&key_at(d, 40)?),
        "fees": (0..n.min(16)).map(|i| Ok(json!({"settledAt": q_at(d, 72 + 40 * i)?, "earned": u64_at(d, 104 + 40 * i)?.to_string()}))).collect::<R<Vec<_>>>()?,
        "position": s(&key_at(d, 712)?), "liquidity": u64_at(d, 744)?.to_string(), "nftMint": s(&key_at(d, 752)?),
    }))
}

// ---------------------------------------------------------------- dispatch

fn dispatch(v: &Value) -> R<Value> {
    let op = text(v, "op")?;
    // Most ops need the program id; PDA/decoder ops that don't simply ignore it.
    let prog = opk(v, "program")?.unwrap_or_default();
    Ok(match op {
        // ---- addresses
        "pda" => {
            let (a, b) = match text(v, "kind")? {
                "global" => (global(&prog)?, 255),
                "pool" => c::pool(&prog, u(v, "id")?),
                "authority" => c::authority(&prog, &pk(v, "pool")?),
                "dead" => c::dead_authority(&prog),
                "holder" => c::holder(&prog, &pk(v, "account")?),
                "deferred" => c::deferred(&prog, &pk(v, "owner")?, &pk(v, "mint")?),
                "asset" => c::asset(&prog, &pk(v, "mint")?),
                "venue" => c::venue(&prog, &pk(v, "account")?),
                "stakePool" => c::stake_pool(&prog, &pk(v, "account")?),
                "staker" => c::staker(&prog, &pk(v, "position")?),
                "adapter" => c::adapter(&prog, &pk(v, "authority")?),
                "hook" => c::hook(&prog, &pk(v, "hookProgram")?),
                "validation" => c::validation(&prog, &pk(v, "mint")?),
                "ata" => c::associated_token(&ATA, &pk(v, "owner")?, &pk(v, "tokenProgram")?, &pk(v, "mint")?),
                k => return Err(format!("unknown pda kind {k}")),
            };
            json!({ "address": s(&a), "bump": b })
        }
        "shareMintLen" => json!(ci::share_mint_len(text(v, "name")?, text(v, "symbol")?).ok_or("name 1-64 bytes, symbol 1-32 bytes")?),

        // ---- decoders
        "decodePool" => pool_json(&pool(v)?, &inner(v)?),
        "decodeGlobal" => {
            let g = st::decode_global(&bytes(v, "data")?).map_err(be)?;
            json!({"poolCount": g.pool_count.to_string(), "manager": s(&g.manager), "protocol": s(&g.protocol), "pendingManager": s(&g.pending_manager)})
        }
        "decodeHolder" => {
            let h = st::decode_holder(&bytes(v, "data")?).map_err(be)?;
            json!({"isVenue": h.is_venue, "pool": s(&h.pool), "shareTokenAccount": s(&h.share_token_account),
                   "earned": h.fees.iter().map(|f| f.earned.to_string()).collect::<Vec<_>>()})
        }
        "decodeDeferred" => {
            let d = st::decode_deferred(&bytes(v, "data")?).map_err(be)?;
            json!({"owner": s(&d.owner), "mint": s(&d.mint), "amount": d.amount.to_string()})
        }
        "decodeVenue" => {
            let x = st::decode_venue(&bytes(v, "data")?).map_err(be)?;
            json!({"owner": s(&x.owner), "registered": x.registered, "adapter": s(&x.adapter), "activationSlot": x.activation_slot.to_string(),
                   "staked": bytes(v, "data")?.get(34) == Some(&1)})
        }
        "decodeAdapter" => {
            let x = st::decode_adapter(&bytes(v, "data")?).map_err(be)?;
            json!({"authority": s(&x.authority), "approved": x.approved})
        }
        "decodeAsset" => {
            let x = st::decode_asset(&bytes(v, "data")?).map_err(be)?;
            json!({"mint": s(&x.mint), "vault": s(&x.vault), "tokenProgram": s(&x.token_program), "liability": x.liability.to_string()})
        }
        "decodeShareMeta" => {
            let m = st::decode_share_mint_metadata(&bytes(v, "data")?, &pk(v, "mint")?, &global(&prog)?, &prog).map_err(be)?;
            json!({"name": m.name, "symbol": m.symbol})
        }
        "decodeStakePool" => decode_stake_pool(&bytes(v, "data")?)?,
        "decodeStaker" => decode_staker(&bytes(v, "data")?)?,

        // ---- views
        "quote" => {
            let p = pool(v)?;
            let q = c::quote::quote_swap(&p.st, u(v, "i")? as usize, u(v, "o")? as usize, flag(v, "exactIn"), u(v, "amount")?, u(v, "now")?)
                .ok_or("the program would reject this swap")?;
            json!({"amountIn": q.amount_in.to_string(), "amountOut": q.amount_out.to_string(), "paidFee": q.paid_fee.to_string()})
        }
        "parseQuoteLogs" => {
            let logs = get(v, "logs")?.as_array().ok_or("`logs` must be an array")?;
            let q = logs.iter().filter_map(Value::as_str).find_map(ci::parse_quote_log).ok_or("no quote in logs")?;
            json!({"amountIn": q.amount_in.to_string(), "amountOut": q.amount_out.to_string(), "paidFee": q.paid_fee.to_string()})
        }
        "parseEvents" => {
            let logs = get(v, "logs")?.as_array().ok_or("`logs` must be an array")?;
            json!(logs.iter().filter_map(Value::as_str).filter_map(ci::parse_pool_event_log).map(|e| format!("{e:?}")).collect::<Vec<_>>())
        }
        "previewJoin" | "previewExit" => {
            let p = pool(v)?;
            let shares = u(v, "shares")?;
            let r = if op == "previewJoin" { st::preview_join(&p.st, shares) } else { st::preview_exit(&p.st, shares) }.map_err(be)?;
            json!(r.iter().map(u128::to_string).collect::<Vec<_>>())
        }
        "earned" => {
            let p = pool(v)?;
            let inner = inner(v)?;
            let h = st::decode_holder(&bytes(v, "holderData")?).map_err(be)?;
            let e = c::fees::earned(&p.st, &h, u(v, "balance")?, &refs(&inner), u(v, "now")?).ok_or("cannot compute earned (inner pools missing?)")?;
            json!(e.iter().map(u64::to_string).collect::<Vec<_>>())
        }

        // ---- setup / admin
        "createAta" => ixs([ata_ix(&pk(v, "payer")?, &pk(v, "owner")?, &pk(v, "mint")?, &pk(v, "tokenProgram")?)]),
        "initialize" => {
            let loader: Pubkey = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
            let programdata = Pubkey::find_program_address(&[prog.as_ref()], &loader).0;
            ixs([ci::initialize(&prog, pk(v, "payer")?, global(&prog)?, pk(v, "protocol")?, prog, programdata, SYSTEM, u(v, "rent")?)])
        }
        "setAdapter" => {
            let auth = pk(v, "adapterAuthority")?;
            let (adapter, bump) = c::adapter(&prog, &auth);
            let accts = ci::AdapterAccounts { manager: pk(v, "manager")?, global: global(&prog)?, adapter_authority: auth, adapter, system_program: SYSTEM };
            ixs([ci::set_adapter(&prog, accts, bump, flag(v, "approved"), u(v, "rent")?)])
        }
        "setHookApproved" => {
            let hp = pk(v, "hookProgram")?;
            let (record, bump) = c::hook(&prog, &hp);
            let accts = ci::HookApprovalAccounts { manager: pk(v, "manager")?, global: global(&prog)?, hook_program: hp, hook_record: record, system_program: SYSTEM };
            ixs([ci::set_hook_approved(&prog, accts, bump, flag(v, "approved"), u(v, "mode")? as u8, u(v, "rent")?).map_err(be)?])
        }

        // ---- launch
        "createShareMint" => {
            let pool = c::pool(&prog, u(v, "poolId")?).0;
            let list = ci::create_share_mint(SYSTEM, TOKEN_2022, prog, pk(v, "payer")?, pk(v, "mint")?, c::authority(&prog, &pool).0,
                global(&prog)?, u(v, "rent")?, text(v, "name")?, text(v, "symbol")?).ok_or("name 1-64 bytes, symbol 1-32 bytes")?;
            ixs(list)
        }
        "createPool" => create_pool(&prog, v)?,
        "initHookMeta" => {
            let share_mint = pk(v, "shareMint")?;
            let (validation, bump) = c::validation(&prog, &share_mint);
            let accts = ci::HookMetaAccounts { payer: pk(v, "payer")?, pool: pk(v, "pool")?, share_mint, validation, system_program: SYSTEM, token_2022_program: TOKEN_2022, global: global(&prog)? };
            ixs([ci::initialize_hook_meta(&prog, accts, bump, u(v, "rent")?)])
        }
        "registerHolder" => {
            let account = pk(v, "shareAccount")?;
            let (holder, bump) = c::holder(&prog, &account);
            let accts = ci::HolderAccounts { payer: pk(v, "payer")?, global: global(&prog)?, pool: pk(v, "pool")?, share_mint: pk(v, "shareMint")?, share_token_account: account, holder, system_program: SYSTEM, token_2022_program: TOKEN_2022 };
            ixs([ci::register_holder(&prog, accts, bump, u(v, "rent")?)])
        }
        "start" => {
            let p = pool(v)?;
            let creator = pk(v, "creator")?;
            let (dead_owner, dead_bump) = c::dead_authority(&prog);
            let share_account = ata(&creator, &p.st.share_mint, &TOKEN_2022);
            let accts = ci::StartAccounts {
                creator, global: global(&prog)?, pool: p.key, share_mint: p.st.share_mint, authority: p.st.authority,
                dead_share_account: ata(&dead_owner, &p.st.share_mint, &TOKEN_2022), dead_authority_bump: dead_bump,
                creator_share_account: share_account, creator_holder: c::holder(&prog, &share_account).0, token_2022_program: TOKEN_2022,
                tokens: p.token_accounts(&prog, &creator), nested_transfers: p.all_nested(&prog, &creator, true)?,
            };
            ixs([ci::start(&prog, accts, u(v, "shares")?, ou(v, "deadline", u64::MAX)?, &u64s(v, "amounts")?).map_err(be)?])
        }

        // ---- liquidity
        "join" => {
            let p = pool(v)?;
            let user = pk(v, "user")?;
            let accts = liquidity(&prog, &p, &user, p.all_nested(&prog, &user, true)?)?;
            ixs([ci::join(&prog, accts, u(v, "shares")?, &u64s(v, "maxIn")?, ou(v, "deadline", u64::MAX)?).map_err(be)?])
        }
        "exit" => {
            let p = pool(v)?;
            let user = pk(v, "user")?;
            let mask = u(v, "deferMask")? as u8;
            // Deferred tokens do not move now, so they take no hook bundle.
            let mut nested = vec![];
            for i in 0..p.st.token_count {
                if mask & (1 << i) != 0 { continue }
                let (us, va) = p.ends(&prog, i, &user)?;
                nested.extend(p.nested(&prog, i, va, us)?);
            }
            let accts = liquidity(&prog, &p, &user, nested)?;
            ixs([ci::exit(&prog, accts, u(v, "shares")?, &u64s(v, "minOut")?, mask, ou(v, "deadline", u64::MAX)?, SYSTEM, &u64s(v, "deferredRent")?).map_err(be)?])
        }

        // ---- trading
        "quoteIx" => {
            let p = pool(v)?;
            let i = u(v, "i")? as usize;
            ixs([ci::quote_swap(&prog, &global(&prog)?, &p.key, &p.st.authority, &c::asset(&prog, &p.token(i)?.mint).0,
                flag(v, "exactIn"), i as u8, u(v, "o")? as u8, u(v, "amount")?)])
        }
        "swap" => swap(&prog, v)?,
        "route" => route(&prog, v)?,

        // ---- fees
        "claimFees" => {
            let p = pool(v)?;
            let inner = inner(v)?;
            let owner = pk(v, "owner")?;
            let index = u(v, "index")? as usize;
            let (mint, tp, vault, nested) = p.fee_slot(&prog, &inner, index)?;
            let share_account = ata(&owner, &p.st.share_mint, &TOKEN_2022);
            let dest = ata(&owner, &mint, &tp);
            let accts = ci::ClaimAccounts {
                owner, global: global(&prog)?, pool: p.key, share_mint: p.st.share_mint, authority: p.st.authority, share_account,
                holder: c::holder(&prog, &share_account).0, mint, vault, destination: dest, token_program: tp, asset: c::asset(&prog, &mint).0,
                token_2022_program: TOKEN_2022, inner_pools: p.inner_pools(),
                hook: nested.map(|ip| resolved(&prog, &mint, &ip, (vault, global(&prog)?), (dest, owner))).transpose()?,
            };
            ixs([ci::claim_fees(&prog, accts, index as u8).map_err(be)?])
        }
        "claimDeferred" => {
            let owner = pk(v, "owner")?;
            let mint = pk(v, "mint")?;
            let tp = pk(v, "tokenProgram")?;
            let g = global(&prog)?;
            ixs([ci::claim_deferred(&prog, ci::DeferredClaimAccounts {
                owner, global: g, mint, vault: ata(&g, &mint, &tp), destination: ata(&owner, &mint, &tp), token_program: tp,
                asset: c::asset(&prog, &mint).0, deferred: c::deferred(&prog, &owner, &mint).0,
            })])
        }
        "payProtocol" => {
            let p = pool(v)?;
            let inner = inner(v)?;
            let index = u(v, "index")? as usize;
            let (mint, tp, vault, nested) = p.fee_slot(&prog, &inner, index)?;
            let proto = pk(v, "protocol")?;
            let dest = ata(&proto, &mint, &tp);
            ixs([ci::pay_protocol_fees(&prog, ci::ProtocolFeeAccounts {
                caller: pk(v, "caller")?, global: global(&prog)?, pool: p.key, authority: p.st.authority, mint, vault,
                protocol_destination: dest, token_program: tp, asset: c::asset(&prog, &mint).0,
                nested: nested.map(|ip| resolved(&prog, &mint, &ip, (vault, global(&prog)?), (dest, proto))).transpose()?,
            }, index as u8)])
        }
        "donate" => {
            let p = pool(v)?;
            let donor = pk(v, "donor")?;
            let i = u(v, "index")? as usize;
            let t = p.token(i)?;
            let (us, va) = p.ends(&prog, i, &donor)?;
            ixs([ci::donate(&prog, ci::DonationAccounts {
                donor, global: global(&prog)?, pool: p.key, authority: p.st.authority, mint: t.mint, vault: t.vault, source: us.0,
                token_program: t.token_program, asset: c::asset(&prog, &t.mint).0, nested: p.nested(&prog, i, us, va)?,
            }, i as u8, u(v, "amount")?)])
        }
        "shareTransfer" => share_transfer(&prog, v)?,

        // ---- venues (13–17) and LeanAMM staking (25–28)
        "registerVenue" => {
            let auth = pk(v, "adapterAuthority")?;
            let account = pk(v, "venueShareAccount")?;
            let (venue, bump) = c::venue(&prog, &account);
            ixs([ci::register_venue(&prog, ci::RegisterVenueAccounts {
                adapter_authority: auth, global: global(&prog)?, venue_share_account: account, venue,
                adapter: c::adapter(&prog, &auth).0, system_program: SYSTEM, holder: c::holder(&prog, &account).0,
            }, bump, u(v, "rent")?)])
        }
        "setVenueAdapter" => {
            let account = pk(v, "venueShareAccount")?;
            let auth = pk(v, "adapterAuthority")?;
            ixs([ci::set_venue_adapter(&prog, pk(v, "manager")?, global(&prog)?, account, c::venue(&prog, &account).0, auth, c::adapter(&prog, &auth).0)])
        }
        "claimVenueFees" => {
            let p = pool(v)?;
            let inner = inner(v)?;
            let auth = pk(v, "adapterAuthority")?;
            let account = pk(v, "venueShareAccount")?;
            let index = u(v, "index")? as usize;
            let (mint, tp, vault, nested) = p.fee_slot(&prog, &inner, index)?;
            let dest = ata(&auth, &mint, &tp);
            ixs([ci::claim_venue_fees(&prog, ci::VenueClaimAccounts {
                adapter_authority: auth, global: global(&prog)?, pool: p.key, share_mint: p.st.share_mint, pool_authority: p.st.authority,
                venue_share_account: account, holder: c::holder(&prog, &account).0, mint, vault, adapter_destination: dest, token_program: tp,
                asset: c::asset(&prog, &mint).0, token_2022_program: TOKEN_2022, inner_pools: p.inner_pools(), venue_owner: account,
                venue: c::venue(&prog, &account).0, adapter: c::adapter(&prog, &auth).0,
                hook: nested.map(|ip| resolved(&prog, &mint, &ip, (vault, global(&prog)?), (dest, auth))).transpose()?,
            }, index as u8).map_err(be)?])
        }
        "venueFeesToProtocol" => {
            let p = pool(v)?;
            let account = pk(v, "venueShareAccount")?;
            ixs([ci::route_inactive_venue_fees(&prog, ci::InactiveVenueAccounts {
                caller: pk(v, "caller")?, global: global(&prog)?, pool: p.key, share_mint: p.st.share_mint, venue_share_account: account,
                holder: c::holder(&prog, &account).0, venue_owner: account, venue: c::venue(&prog, &account).0,
                adapter: c::adapter(&prog, &pk(v, "adapterAuthority")?).0, token_2022_program: TOKEN_2022, inner_pools: p.inner_pools(),
            }, u(v, "index")? as u8)])
        }
        "initStaking" => {
            let (head, account) = stake_head(&prog, v)?;
            ixs([ci::init_staking(&prog, head, c::stake_pool(&prog, &account).1, u(v, "rent")?)])
        }
        "stake" | "unstake" => {
            let (head, account) = stake_head(&prog, v)?;
            let signer = head.signer;
            let position = pk(v, "position")?;
            let nft = pk(v, "nftMint")?;
            let sp = c::stake_pool(&prog, &account).0;
            let (staker, bump) = c::staker(&prog, &position);
            let p = ci::PositionAccounts {
                position, nft_mint: nft, staker_nft: ata(&signer, &nft, &TOKEN), custody_nft: ata(&sp, &nft, &TOKEN), staker, token_program: TOKEN,
            };
            ixs([if op == "stake" { ci::stake(&prog, head, p, bump, u(v, "rent")?) } else { ci::unstake(&prog, head, p) }])
        }
        "claimStaked" => {
            let (head, _) = stake_head(&prog, v)?;
            let p = pool(v)?;
            let inner = inner(v)?;
            let index = u(v, "index")? as usize;
            let (mint, tp, vault, nested) = p.fee_slot(&prog, &inner, index)?;
            if nested.is_some() { return Err("nested-share fee slots cannot be claimed by stakers yet".into()) }
            let position = pk(v, "position")?;
            let dest = ata(&head.signer, &mint, &tp);
            ixs([ci::claim_staked(&prog, head, ci::StakerClaimAccounts {
                position, staker: c::staker(&prog, &position).0, mint, vault, destination: dest, token_program: tp, asset: c::asset(&prog, &mint).0,
            }, index as u8)])
        }
        _ => return Err(format!("unknown op {op}")),
    })
}

fn ata_ix(payer: &Pubkey, owner: &Pubkey, mint: &Pubkey, tp: &Pubkey) -> Instruction {
    use solana_instruction::AccountMeta as M;
    Instruction {
        program_id: ATA,
        accounts: vec![M::new(*payer, true), M::new(ata(owner, mint, tp), false), M::new_readonly(*owner, false),
            M::new_readonly(*mint, false), M::new_readonly(SYSTEM, false), M::new_readonly(*tp, false)],
        data: vec![1], // CreateIdempotent
    }
}

fn liquidity(prog: &Pubkey, p: &Pool, user: &Pubkey, nested: Vec<ci::ResolvedShareTransferAccounts>) -> R<ci::LiquidityAccounts> {
    let share_account = ata(user, &p.st.share_mint, &TOKEN_2022);
    Ok(ci::LiquidityAccounts {
        user: *user, global: global(prog)?, pool: p.key, share_mint: p.st.share_mint, authority: p.st.authority, share_account,
        holder: c::holder(prog, &share_account).0, token_2022_program: TOKEN_2022, tokens: p.token_accounts(prog, user), nested_transfers: nested,
    })
}

/// `tokens: [{mint, tokenProgram, weight, innerPool?, assetRent}]` in any order; sorted here.
fn create_pool(prog: &Pubkey, v: &Value) -> R<Value> {
    let mut tokens = get(v, "tokens")?.as_array().ok_or("`tokens` must be an array")?
        .iter().map(|t| Ok((pk(t, "mint")?, pk(t, "tokenProgram")?, opk(t, "innerPool")?, u(t, "weight")?, ou(t, "assetRent", 0)?)))
        .collect::<R<Vec<_>>>()?;
    tokens.sort_by_key(|t| t.0.to_bytes());
    let id = u(v, "poolId")?;
    let (pool, pool_bump) = c::pool(prog, id);
    let (authority, auth_bump) = c::authority(prog, &pool);
    let accts = ci::CreatePoolAccounts {
        payer: pk(v, "payer")?, global: global(prog)?, pool, system_program: SYSTEM, share_mint: pk(v, "shareMint")?, authority,
        token_2022_program: TOKEN_2022, associated_token_program: ATA,
        tokens: tokens.iter().map(|t| ci::PoolTokenAccounts { mint: t.0, vault: ata(&global(prog).unwrap(), &t.0, &t.1), token_program: t.1, asset: c::asset(prog, &t.0).0, inner_pool: t.2 }).collect(),
        hook: opk(v, "hookProgram")?.map(|h| (h, c::hook(prog, &h).0)),
    };
    let inits: Vec<_> = tokens.iter().map(|t| PoolAssetInit { asset_bump: c::asset(prog, &t.0).1, rent_top_up: t.4 }).collect();
    let weights: Vec<u64> = tokens.iter().map(|t| t.3).collect();
    let ix = ci::create_pool(prog, accts, pool_bump, auth_bump, u(v, "poolRent")?, u(v, "authorityRent")?, u(v, "swapFee")?, &weights, &inits, text(v, "name")?, text(v, "symbol")?).map_err(be)?;
    Ok(json!({ "pool": s(&pool), "authority": s(&authority), "mints": tokens.iter().map(|t| s(&t.0)).collect::<Vec<_>>(), "instructions": ixs([ix]) }))
}

fn hook_of(p: &Pool) -> Option<ci::PoolHookAccounts> {
    // ponytail: callbacks with zero extra accounts; add `extra_accounts` input when a hook needs them.
    p.st.hook_program.filter(|_| p.st.hook_flags != 0).map(|program| ci::PoolHookAccounts { program, extra_accounts: vec![] })
}

fn callback(prog: &Pubkey, p: &Pool, trader: &Pubkey, i: usize, o: usize, phase: ci::PoolHookPhase) -> R<Instruction> {
    let hook = hook_of(p).ok_or("pool has no callbacks")?;
    Ok(ci::pool_hook_callback(&hook, p.key, global(prog)?, *trader, p.st.id, p.token(i)?.mint, p.token(o)?.mint, phase))
}

fn after_phase(v: &Value) -> R<ci::PoolHookPhase> {
    Ok(ci::PoolHookPhase::AfterSwap { amount_in: u(v, "quoteIn").map_err(|_| "a pool with an after-swap callback needs quoteIn/quoteOut")?, amount_out: u(v, "quoteOut")? })
}

/// Opcode 8, wrapped in the pool's before/after callbacks when it has them.
fn swap(prog: &Pubkey, v: &Value) -> R<Value> {
    let p = pool(v)?;
    let trader = pk(v, "trader")?;
    let recipient = opk(v, "recipient")?.unwrap_or(trader);
    let (i, o) = (u(v, "i")? as usize, u(v, "o")? as usize);
    let (ti, to) = (p.token(i)?, p.token(o)?);
    let (ui, vi) = p.ends(prog, i, &trader)?;
    let (uo, vo) = p.ends(prog, o, &recipient)?;
    let accts = ci::SwapAccounts {
        trader, global: global(prog)?, pool: p.key, authority: p.st.authority,
        input_mint: ti.mint, input_vault: ti.vault, input_asset: c::asset(prog, &ti.mint).0, trader_source: ui.0, input_token_program: ti.token_program,
        output_mint: to.mint, output_vault: to.vault, output_asset: c::asset(prog, &to.mint).0, recipient_destination: uo.0, output_token_program: to.token_program,
        hooked_tokens: p.nested(prog, i, ui, vi)?.into_iter().chain(p.nested(prog, o, vo, uo)?).collect(),
        pool_hook: hook_of(&p),
    };
    let ix = ci::swap(prog, accts, flag(v, "exactIn"), i as u8, o as u8, u(v, "amount")?, u(v, "limit")?, ou(v, "deadline", u64::MAX)?);
    let mut list = vec![];
    if hook_of(&p).is_some() && p.st.hook_flags & 1 != 0 { list.push(callback(prog, &p, &trader, i, o, ci::PoolHookPhase::BeforeSwap)?) }
    list.push(ix);
    if hook_of(&p).is_some() && p.st.hook_flags & 2 != 0 { list.push(callback(prog, &p, &trader, i, o, after_phase(v)?)?) }
    Ok(ixs(list))
}

/// Opcode 11. `steps: [{pool, poolData, i, o, exactIn, amount ("max" chains), limit, quoteIn?, quoteOut?}]`.
fn route(prog: &Pubkey, v: &Value) -> R<Value> {
    let trader = pk(v, "trader")?;
    let recipient = opk(v, "recipient")?.unwrap_or(trader);
    let g = global(prog)?;
    let steps = get(v, "steps")?.as_array().ok_or("`steps` must be an array")?;
    let mut pools = vec![];
    for x in steps {
        pools.push((pool(x)?, u(x, "i")? as usize, u(x, "o")? as usize));
    }
    let mut accts = vec![];
    let mut route = vec![];
    let mut bundles: Vec<ci::RouteHookAccounts> = vec![];
    let mut seen = vec![];
    for ((p, i, o), x) in pools.iter().zip(steps) {
        let (ti, to) = (p.token(*i)?, p.token(*o)?);
        accts.push(ci::RouteStepAccounts {
            pool: p.key, authority: p.st.authority,
            input_mint: ti.mint, input_vault: ti.vault, input_asset: c::asset(prog, &ti.mint).0, trader_source: ata(&trader, &ti.mint, &ti.token_program), input_token_program: ti.token_program,
            output_mint: to.mint, output_vault: to.vault, output_asset: c::asset(prog, &to.mint).0, recipient_destination: ata(&recipient, &to.mint, &to.token_program), output_token_program: to.token_program,
        });
        let amount = if get(x, "amount")?.as_str() == Some("max") { u64::MAX } else { u(x, "amount")? };
        route.push(SwapStep { pool_id: p.st.id, token_in_index: *i as u8, token_out_index: *o as u8, exact_in: flag(x, "exactIn"), amount, limit: u(x, "limit")? });
        // One 6-account bundle per distinct nested share mint, first appearance, input before output.
        for k in [*i, *o] {
            let t = p.token(k)?;
            let Some(inner) = t.inner_pool else { continue };
            if seen.contains(&t.mint) { continue }
            seen.push(t.mint);
            let ep = |owner: &Pubkey| ci::TokenAccountEndpoint { token_account: ata(owner, &t.mint, &t.token_program), owner: *owner };
            bundles.push(ci::RouteHookAccounts::for_endpoints(prog, &t.mint, &inner, ep(&trader), ep(&recipient),
                ci::TokenAccountEndpoint { token_account: t.vault, owner: g }).map_err(be)?);
        }
    }
    let hooks: Vec<_> = pools.iter().map(|(p, ..)| hook_of(p)).collect();
    let ix = ci::swap_route(prog, trader, g, recipient, &accts, &hooks, &bundles, ou(v, "deadline", u64::MAX)?, &route).map_err(be)?;
    let mut list = vec![];
    for (p, i, o) in &pools {
        if hook_of(p).is_some() && p.st.hook_flags & 1 != 0 { list.push(callback(prog, p, &trader, *i, *o, ci::PoolHookPhase::BeforeSwap)?) }
    }
    list.push(ix);
    for ((p, i, o), x) in pools.iter().zip(steps) {
        if hook_of(p).is_some() && p.st.hook_flags & 2 != 0 { list.push(callback(prog, p, &trader, *i, *o, after_phase(x)?)?) }
    }
    Ok(ixs(list))
}

/// Token-2022 TransferChecked of pool shares with the hook's extra accounts (as Token-2022
/// resolves them from the ExtraAccountMetaList: pool, both holders, inner pools, program, list).
fn share_transfer(prog: &Pubkey, v: &Value) -> R<Value> {
    use solana_instruction::AccountMeta as M;
    let p = pool(v)?;
    let from = pk(v, "from")?;
    let src = ata(&from, &p.st.share_mint, &TOKEN_2022);
    let dst = match opk(v, "toAccount")? { Some(a) => a, None => ata(&pk(v, "toOwner")?, &p.st.share_mint, &TOKEN_2022) };
    let mut data = vec![12];
    data.extend_from_slice(&u(v, "amount")?.to_le_bytes());
    data.push(p.st.share_decimals);
    let mut keys = vec![
        M::new(src, false), M::new_readonly(p.st.share_mint, false), M::new(dst, false), M::new_readonly(from, true),
        M::new(p.key, false), M::new(c::holder(prog, &src).0, false), M::new(c::holder(prog, &dst).0, false),
    ];
    keys.extend(p.inner_pools().iter().map(|k| M::new(*k, false)));
    keys.push(M::new_readonly(*prog, false));
    keys.push(M::new_readonly(c::validation(prog, &p.st.share_mint).0, false));
    Ok(ixs([Instruction { program_id: TOKEN_2022, accounts: keys, data }]))
}

fn stake_head(prog: &Pubkey, v: &Value) -> R<(ci::StakeHeadAccounts, Pubkey)> {
    let p = pool(v)?;
    let account = pk(v, "venueShareAccount")?;
    Ok((ci::StakeHeadAccounts {
        signer: pk(v, "signer")?, global: global(prog)?, pool: p.key, share_mint: p.st.share_mint, venue_share_account: account,
        venue_holder: c::holder(prog, &account).0, venue: c::venue(prog, &account).0, stake_pool: c::stake_pool(prog, &account).0,
        amm_pool: pk(v, "ammPool")?, inner_pools: p.inner_pools(),
    }, account))
}

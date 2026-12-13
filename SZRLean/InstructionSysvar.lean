import LeanSVM

/-! Read the top-level Instructions sysvar without allocating deserialized instructions. -/

open LeanSVM

namespace SZRLean.InstructionSysvar

@[noinline] private def isInstructionsSysvar (account : AccountView) : SolanaM Bool := do
  let expected ← stackAlloc 32
  storeU64 expected 0 0x66d17b1817d5a706
  storeU64 expected 8 0xc0c2fd5504d4da35
  storeU64 expected 16 0xa57556218fc624c1
  storeU64 expected 24 0x000000085fcbbadb
  pubkeyEq (AccountView.keyPtr account) expected

def isInstructionsSysvarAccount (account : AccountView) : SolanaM Bool :=
  isInstructionsSysvar account

/-- The index of the currently executing top-level instruction, or `UInt64.max` when the
    supplied account is not a valid Instructions sysvar. -/
def currentInstructionIndex (instructions : AccountView) : SolanaM UInt64 := do
  if !(← isInstructionsSysvar instructions) then return 0xFFFFFFFFFFFFFFFF
  let length ← AccountView.dataLen instructions
  if length < 8 then return 0xFFFFFFFFFFFFFFFF
  let data := AccountView.dataPtr instructions
  let count := (← loadU16 data 0).toUInt64
  let current := (← loadU16 data (length - 2)).toUInt64
  if count == 0 || current >= count then return 0xFFFFFFFFFFFFFFFF
  return current

/-- True only when this program is currently executing transaction instruction zero. -/
def isCurrentInstructionFirst (instructions : AccountView) : SolanaM Bool := do
  return (← currentInstructionIndex instructions) == 0

/-- True when one top-level instruction has the supplied program id and exact data bytes. -/
@[noinline] def instructionAtMatchesData
    (instructions : AccountView) (index : UInt64) (programId expectedData : Ptr)
    (expectedLength expectedAccountCount : UInt64) : SolanaM Bool := do
  if !(← isInstructionsSysvar instructions) then return false
  let length ← AccountView.dataLen instructions
  if length < 8 then return false
  let data := AccountView.dataPtr instructions
  let count := (← loadU16 data 0).toUInt64
  let instructionEnd := length - 2
  if index >= count || count * 2 + 2 > instructionEnd then return false
  let offset := (← loadU16 data (2 + index * 2)).toUInt64
  if offset < 2 + count * 2 || offset + 2 > instructionEnd then return false
  let accountCount := (← loadU16 data offset).toUInt64
  if accountCount != expectedAccountCount then return false
  let programOffset := offset + 2 + accountCount * 33
  if programOffset + 34 > instructionEnd then return false
  if !(← pubkeyEq (data + programOffset) programId) then return false
  let dataLength := (← loadU16 data (programOffset + 32)).toUInt64
  let dataOffset := programOffset + 34
  if (expectedLength != 105 && expectedLength != 121) || dataLength != expectedLength ||
      dataOffset + dataLength > instructionEnd then return false
  let actual := data + dataOffset
  if (← loadU64 actual 0) != (← loadU64 expectedData 0) then return false
  if (← loadU64 actual 8) != (← loadU64 expectedData 8) then return false
  if (← loadU64 actual 16) != (← loadU64 expectedData 16) then return false
  if (← loadU64 actual 24) != (← loadU64 expectedData 24) then return false
  if (← loadU64 actual 32) != (← loadU64 expectedData 32) then return false
  if (← loadU64 actual 40) != (← loadU64 expectedData 40) then return false
  if (← loadU64 actual 48) != (← loadU64 expectedData 48) then return false
  if (← loadU64 actual 56) != (← loadU64 expectedData 56) then return false
  if (← loadU64 actual 64) != (← loadU64 expectedData 64) then return false
  if (← loadU64 actual 72) != (← loadU64 expectedData 72) then return false
  if (← loadU64 actual 80) != (← loadU64 expectedData 80) then return false
  if (← loadU64 actual 88) != (← loadU64 expectedData 88) then return false
  if (← loadU64 actual 96) != (← loadU64 expectedData 96) then return false
  if expectedLength == 121 then
    if (← loadU64 actual 104) != (← loadU64 expectedData 104) then return false
    if (← loadU64 actual 112) != (← loadU64 expectedData 112) then return false
  return (← loadU8 actual (expectedLength - 1)) ==
    (← loadU8 expectedData (expectedLength - 1))

/-- True only when a top-level instruction contains `expectedKey` at one account index. -/
@[noinline] def instructionAtAccountKeyMatches
    (instructions : AccountView) (index accountIndex : UInt64) (expectedKey : Ptr) :
    SolanaM Bool := do
  if !(← isInstructionsSysvar instructions) then return false
  let length ← AccountView.dataLen instructions
  if length < 8 then return false
  let data := AccountView.dataPtr instructions
  let count := (← loadU16 data 0).toUInt64
  let instructionEnd := length - 2
  if index >= count || count * 2 + 2 > instructionEnd then return false
  let offset := (← loadU16 data (2 + index * 2)).toUInt64
  if offset < 2 + count * 2 || offset + 2 > instructionEnd then return false
  let accountCount := (← loadU16 data offset).toUInt64
  if accountIndex >= accountCount then return false
  let keyOffset := offset + 3 + accountIndex * 33
  if keyOffset + 32 > instructionEnd then return false
  return (← pubkeyEq (data + keyOffset) expectedKey)

/-- True only when transaction instruction zero is this program's guard opener carrying
    `expectedNonce`. Malformed or absent sysvar data returns false. -/
def firstInstructionMatches
    (instructions : AccountView) (programId : Ptr) (opcode : UInt8)
    (expectedNonce : UInt64) : SolanaM Bool := do
  if !(← isInstructionsSysvar instructions) then return false
  let length ← AccountView.dataLen instructions
  if length < 8 then return false
  let data := AccountView.dataPtr instructions
  let count := (← loadU16 data 0).toUInt64
  if count == 0 then return false
  let current := (← loadU16 data (length - 2)).toUInt64
  if current >= count then return false
  let firstOffset := (← loadU16 data 2).toUInt64
  if firstOffset + 2 > length - 2 then return false
  let accountCount := (← loadU16 data firstOffset).toUInt64
  let programOffset := firstOffset + 2 + accountCount * 33
  if programOffset + 34 > length - 2 then return false
  if !(← pubkeyEq (data + programOffset) programId) then return false
  let instructionDataLength := (← loadU16 data (programOffset + 32)).toUInt64
  let instructionDataOffset := programOffset + 34
  if instructionDataLength < 9 || instructionDataOffset + instructionDataLength > length - 2 then
    return false
  if (← loadU8 data instructionDataOffset) != opcode then return false
  return (← loadU64 data (instructionDataOffset + 1)) == expectedNonce

/-- True only when the current top-level instruction is this program and opcode. -/
def currentInstructionMatches
    (instructions : AccountView) (programId : Ptr) (opcode : UInt8) : SolanaM Bool := do
  if !(← isInstructionsSysvar instructions) then return false
  let length ← AccountView.dataLen instructions
  if length < 8 then return false
  let data := AccountView.dataPtr instructions
  let count := (← loadU16 data 0).toUInt64
  let current := (← loadU16 data (length - 2)).toUInt64
  if count == 0 || current >= count then return false
  let instructionDataEnd := length - 2
  let offsetsEnd := 2 + count * 2
  if offsetsEnd > instructionDataEnd then return false
  let offset := (← loadU16 data (2 + current * 2)).toUInt64
  if offset + 2 > instructionDataEnd then return false
  let accountCount := (← loadU16 data offset).toUInt64
  let programOffset := offset + 2 + accountCount * 33
  if programOffset + 34 > instructionDataEnd then return false
  if !(← pubkeyEq (data + programOffset) programId) then return false
  let dataLength := (← loadU16 data (programOffset + 32)).toUInt64
  let dataOffset := programOffset + 34
  if dataLength == 0 || dataOffset + dataLength > instructionDataEnd then return false
  return (← loadU8 data dataOffset) == opcode

/-- Pointer to the program key of the active top-level instruction, or 0. -/
private def currentInstructionProgram (instructions : AccountView) : SolanaM Ptr := do
  if !(← isInstructionsSysvar instructions) then return 0
  let length ← AccountView.dataLen instructions
  if length < 8 then return 0
  let data := AccountView.dataPtr instructions
  let count := (← loadU16 data 0).toUInt64
  let current := (← loadU16 data (length - 2)).toUInt64
  let instructionEnd := length - 2
  if count == 0 || current >= count || 2 + count * 2 > instructionEnd then return 0
  let offset := (← loadU16 data (2 + current * 2)).toUInt64
  if offset < 2 + count * 2 || offset + 2 > instructionEnd then return 0
  let accountCount := (← loadU16 data offset).toUInt64
  let programOffset := offset + 2 + accountCount * 33
  if programOffset + 34 > instructionEnd then return 0
  return data + programOffset

/-- True when the active top-level instruction runs `programId`. -/
def currentInstructionProgramIs (instructions : AccountView) (programId : Ptr) : SolanaM Bool := do
  let program ← currentInstructionProgram instructions
  if program == 0 then return false
  pubkeyEq program programId

private def currentPoolHookCallbackData
    (instructions : AccountView) (programId : Ptr) : SolanaM Ptr := do
  let program ← currentInstructionProgram instructions
  if program == 0 then return 0
  if !(← pubkeyEq program programId) then return 0
  let instructionEnd := (← AccountView.dataLen instructions) - 2
  let dataLength := (← loadU16 program 32).toUInt64
  let dataOffset := program + 34 - AccountView.dataPtr instructions
  if (dataLength != 105 && dataLength != 121) || dataOffset + dataLength > instructionEnd then
    return 0
  let callbackData := program + 34
  if (← loadU8 callbackData 0) > 1 then return 0
  return callbackData

/-- True when the active top-level instruction is a pool-hook callback from `programId`. -/
def currentInstructionIsPoolHookCallback
    (instructions : AccountView) (programId : Ptr) : SolanaM Bool := do
  return (← currentPoolHookCallbackData instructions programId) != 0

/-- True when the active top-level pool-hook callback names `poolId`. -/
def currentInstructionCallbackMatchesPool
    (instructions : AccountView) (programId : Ptr) (poolId : UInt64) : SolanaM Bool := do
  let callbackData ← currentPoolHookCallbackData instructions programId
  if callbackData == 0 then return false
  return (← loadU64 callbackData 1) == poolId

end SZRLean.InstructionSysvar

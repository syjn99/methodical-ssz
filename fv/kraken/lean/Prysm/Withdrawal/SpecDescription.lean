module

public import EthLib.Serialization.Ssz

@[expose] public section

/-!
# Independent hand `Desc` of `v1.Withdrawal`

This description is written by hand from consensus-specs capella (`ethereum/consensus-specs` release `v1.7.0-beta.4`, `specs/capella/beacon-chain.md`).
It does not use the checker description `Prysm/Withdrawal/SpecChecker.lean`.

    class Withdrawal(Container):
        index: WithdrawalIndex              # uint64
        validator_index: ValidatorIndex     # uint64
        address: ExecutionAddress           # Bytes20
        amount: Gwei                        # uint64

The capella custom type `WithdrawalIndex` and the phase0 custom types `ValidatorIndex` and `Gwei` are `uint64`.
The custom type `ExecutionAddress` is `Bytes20`.
-/

namespace Prysm.Withdrawal
open EthLib.Serialization.Ssz

/-- consensus-specs capella `Withdrawal`. -/
def desc : Desc := .container ["index", "validator_index", "address", "amount"]
  [.uint 8, .uint 8, .byteVector 20, .uint 8]

end Prysm.Withdrawal

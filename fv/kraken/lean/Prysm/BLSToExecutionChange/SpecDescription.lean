module

public import EthLib.Serialization.Ssz

@[expose] public section

/-!
# Independent hand `Desc` of `v1alpha1.BLSToExecutionChange`

This description is written by hand from consensus-specs capella (`ethereum/consensus-specs` release `v1.7.0-beta.4`, `specs/capella/beacon-chain.md`).
It does not use the checker description `Prysm/BLSToExecutionChange/SpecChecker.lean`.

    class BLSToExecutionChange(Container):
        validator_index: ValidatorIndex     # uint64
        from_bls_pubkey: BLSPubkey          # Bytes48
        to_execution_address: ExecutionAddress  # Bytes20

The phase0 custom type `ValidatorIndex` is `uint64`, and `BLSPubkey` is `Bytes48`.
The custom type `ExecutionAddress` is `Bytes20`.
-/

namespace Prysm.BLSToExecutionChange
open EthLib.Serialization.Ssz

/-- consensus-specs capella `BLSToExecutionChange`. -/
def desc : Desc := .container ["validator_index", "from_bls_pubkey", "to_execution_address"]
  [.uint 8, .byteVector 48, .byteVector 20]

end Prysm.BLSToExecutionChange

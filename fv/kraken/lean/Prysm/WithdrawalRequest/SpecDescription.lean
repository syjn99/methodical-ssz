module

public import EthLib.Serialization.Ssz

@[expose] public section

/-!
# Independent hand `Desc` of `v1.WithdrawalRequest`

This description is written by hand from consensus-specs electra (`ethereum/consensus-specs` release `v1.7.0-beta.4`, `specs/electra/beacon-chain.md`).
It does not use the checker description `Prysm/WithdrawalRequest/SpecChecker.lean`.

    class WithdrawalRequest(Container):
        source_address: ExecutionAddress    # Bytes20
        validator_pubkey: BLSPubkey         # Bytes48
        amount: Gwei                        # uint64

The custom type `ExecutionAddress` is `Bytes20`.
The phase0 custom type `BLSPubkey` is `Bytes48`, and `Gwei` is `uint64`.
-/

namespace Prysm.WithdrawalRequest
open EthLib.Serialization.Ssz

/-- consensus-specs electra `WithdrawalRequest`. -/
def desc : Desc := .container ["source_address", "validator_pubkey", "amount"]
  [.byteVector 20, .byteVector 48, .uint 8]

end Prysm.WithdrawalRequest

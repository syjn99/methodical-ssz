module

public import EthLib.Serialization.Ssz

@[expose] public section

/-!
# Independent hand `Desc` of `v1.ConsolidationRequest`

This description is written by hand from consensus-specs electra (`ethereum/consensus-specs` release `v1.7.0-beta.4`, `specs/electra/beacon-chain.md`).
It does not use the checker description `Prysm/ConsolidationRequest/SpecChecker.lean`.

    class ConsolidationRequest(Container):
        source_address: ExecutionAddress    # Bytes20
        source_pubkey: BLSPubkey            # Bytes48
        target_pubkey: BLSPubkey            # Bytes48

The custom type `ExecutionAddress` is `Bytes20`.
The phase0 custom type `BLSPubkey` is `Bytes48`.
-/

namespace Prysm.ConsolidationRequest
open EthLib.Serialization.Ssz

/-- consensus-specs electra `ConsolidationRequest`. -/
def desc : Desc := .container ["source_address", "source_pubkey", "target_pubkey"]
  [.byteVector 20, .byteVector 48, .byteVector 48]

end Prysm.ConsolidationRequest

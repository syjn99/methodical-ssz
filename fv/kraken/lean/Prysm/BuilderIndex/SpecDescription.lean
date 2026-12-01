module

public import EthLib.Serialization.Ssz

@[expose] public section

/-!
# Independent hand `Desc` of `primitives.BuilderIndex`

This description is written by hand from consensus-specs gloas (`specs/gloas/beacon-chain.md`, section "New `BuilderIndex`"): `class BuilderIndex(Uint64)`.
EthLib `Desc.uint` takes a byte width, so the type is `.uint 8`.
No Desc checker record exists for the type, so the type has no `checkerDesc`.
-/

namespace Prysm.BuilderIndex
open EthLib.Serialization.Ssz

/-- consensus-specs gloas `BuilderIndex`. -/
def desc : Desc := .uint 8

end Prysm.BuilderIndex

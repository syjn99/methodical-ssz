module

public import Kraken.X64.Parser
public import Machine.Include

@[expose] public section

/-!
# Code of `primitives.BuilderIndex`

This module holds the program constant `Code.unmarshalSSZ` of `primitives.BuilderIndex`.
It also holds the label abbreviation `Code.unmarshalSSZLabel`.
The program constant includes a `.S` file of the link set `prysm/go1.26.10/link-set/norm`.
The link set comes from the ELF of `prysm/go1.26.10/build-ids.txt`.
This file is written by hand.
-/

namespace Prysm.BuilderIndex

/-- `(*primitives.BuilderIndex).UnmarshalSSZ` (hand-written, `consensus-types/primitives/builder_index.go`). -/
def Code.unmarshalSSZ : Program := include_x64_code "../prysm/go1.26.10/link-set/norm/github.com_OffchainLabs_prysm_v7_consensus_types_primitives.BuilderIndex.UnmarshalSSZ.S"

/-- The label of the BuilderIndex decoder (the call target in the decoders of the containers with a BuilderIndex field). -/
abbrev Code.unmarshalSSZLabel : String := "github.com_OffchainLabs_prysm_v7_consensus_types_primitives.BuilderIndex.UnmarshalSSZ"

end Prysm.BuilderIndex

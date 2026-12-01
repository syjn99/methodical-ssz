/-
The decoder theorem with the `encoding/binary` spec from Perennial's own proof, and the axiom report.
-/
import Proof.Checkpoint.Decode
import Perennial.Proof.encoding.binary.Link

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint.Assumptions]

/-- `Checkpoint.wp_UnmarshalSSZ` with no spec hypothesis left. -/
theorem Checkpoint.wp_UnmarshalSSZ_closed :
    type_of% (Checkpoint.wp_UnmarshalSSZ (GF := GF) (hG := hG) encoding.binary.littleEndian.wp_Uint64) :=
  Checkpoint.wp_UnmarshalSSZ (GF := GF) (hG := hG) encoding.binary.littleEndian.wp_Uint64

end proof

end github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint

end Perennial

#print axioms Perennial.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint.Checkpoint.wp_UnmarshalSSZ_closed
#print axioms Perennial.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint.wp_initialize'
#print axioms Perennial.github_com.OffchainLabs.methodical_ssz.ssz.wp_initialize'
#print axioms Perennial.CheckpointBytes.deserialize_ok
#print axioms Perennial.CheckpointBytes.deserialize_err
#print axioms Perennial.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint.Checkpoint.wp_UnmarshalSSZ
#print axioms Perennial.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint.Epoch.wp_UnmarshalSSZ_8
#print axioms Perennial.encoding.binary.littleEndian.wp_Uint64
#print axioms Perennial.encoding.binary.wp_initialize'
#print axioms Perennial.fmt.wp_initialize'
#print axioms Perennial.fmt.wp_Errorf
#print axioms Perennial.errors.wp_initialize'

/-
The `isPkgInit` of the translated `checkpoint` package and the proof of its initializer.
-/
import Goose.GeneratedProof.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint
import Proof.Ssz
import Perennial.Proof.encoding.binary.Link

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint :=
  build_get_is_pkg_init_wf

end wps

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint.Assumptions]

/-- The `checkpoint` package initializer: it initializes `encoding/binary`, `fmt` and `ssz`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply encoding.binary.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hbin⟩
  wp_apply github_com.OffchainLabs.methodical_ssz.ssz.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hssz⟩
  wp_apply fmt.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hfmt⟩
  iframe Hown
  is_pkg_init_finish

end proof

end github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint

end Perennial

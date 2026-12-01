/-
The `isPkgInit` of the translated `ssz` package and the proof of its initializer.
goose translates only `ssz/error.go` (see `../../gen.sh`).
The decoder proof needs one fact of it: the global `ErrSize` holds `errors.New("incorrect size")`.
-/
import Goose.GeneratedProof.github_com.OffchainLabs.methodical_ssz.ssz
import Perennial.Proof.errors.NewVar
import Perennial.Proof.fmt.Base
import Perennial.Proof.errors.Link
import Perennial.Proof.fmt.Link

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.OffchainLabs.methodical_ssz.ssz

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.OffchainLabs.methodical_ssz.ssz.Assumptions]

/-- The package-initialized state: `ErrSize` holds `errors.New("incorrect size")`. -/
abbrev isInit : IProp GF :=
  iprop("#HErrSize" ∷ errors.newVar ErrSize go!"incorrect size" ∗ "_" ∷ True)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.ssz :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.ssz :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.ssz ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.ssz

end wps

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.OffchainLabs.methodical_ssz.ssz.Assumptions]

theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.OffchainLabs.methodical_ssz.ssz get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.OffchainLabs.methodical_ssz.ssz }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrRootSizeInvalid go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrIncorrectListSize go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrIncorrectByteSize go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrVectorLength go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrSize go.error as HES
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrOffset go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrListTooBig go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInvalidVariableOffset go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrInvalidSerialization go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrEmptyBitlist go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrBytesLength go.error as _
  wp_apply wp_GlobalAlloc (V := GoInterface) ErrBitvectorPadding go.error as _
  wp_apply fmt.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hfmt⟩
  wp_apply errors.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Herrors⟩
  wp_apply errors.wp_New_errorString as %_ _
  wp_apply errors.wp_New_errorString as %_ _
  wp_apply errors.wp_New_errorString as %_ _
  wp_apply errors.wp_New_errorString as %_ _
  wp_apply errors.wp_New_errorString as %_ _
  wp_apply errors.wp_New_errorString as %_ _
  wp_apply errors.wp_New_errorString as %_ _
  wp_apply errors.wp_New_errorString as %xES #EES
  ipersist HES
  wp_apply errors.wp_New_errorString as %_ _
  ihave Hnil1 := ownSlice_nil (V := GoAny) (GF := GF) (DFrac.own 1)
  wp_apply fmt.wp_Errorf _ slice.nil [] (fun ii h => by simp at h) $$ [$Hnil1] as %_ _
  ihave Hnil2 := ownSlice_nil (V := GoAny) (GF := GF) (DFrac.own 1)
  wp_apply fmt.wp_Errorf _ slice.nil [] (fun ii h => by simp at h) $$ [$Hnil2] as %_ _
  wp_apply errors.wp_New_errorString as %_ _
  ihave #NES : errors.newVar (GF := GF) ErrSize go!"incorrect size" $$ []
  · iunfold errors.newVar
    iexists _
    iframe HES EES
  iframe Hown
  is_pkg_init_finish
  iunfold isInit
  iframe NES

end proof


end github_com.OffchainLabs.methodical_ssz.ssz

end Perennial

/-
The stand-in `Epoch.UnmarshalSSZ` on an 8-byte input:

    func (e *Epoch) UnmarshalSSZ(buf []byte) error {
        if len(buf) != 8 { return ssz.ErrSize }
        *e = Epoch(binary.LittleEndian.Uint64(buf))
        return nil
    }
-/
import Proof.Checkpoint.Package
import Perennial.Proof.encoding.binary.PtrMethods
import Perennial.Spec.encoding.binary.littleEndian__Uint64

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

local notation "pkg" => pkg_id.github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint

theorem Epoch.wp_UnmarshalSSZ_8
    (wp_littleEndian_Uint64 : encoding.binary.littleEndian.Uint64.spec (GF := GF) (hG := hG))
    (e : Loc) (x : Epoch) (buf : GoSlice) (bs : List w8) (dq : DFrac) (hlen : bs.length = 8) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ e ↦ x ∗ buf ↦*{dq} bs }}
      (App (Val (e @!! go.GoType.PointerType Epoch.ty @!! go!"UnmarshalSSZ")) (Val #buf))
    {{ RET #(interface.nil : GoInterface); e ↦ (leToU64 bs : Epoch) ∗ buf ↦*{dq} bs }} := by
  wp_start as ⟨He, Hb⟩
  ihave %Hl := ownSlice_len _ _ _ $$ Hb
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  have h8 : buf.len = W64 8 := by
    have := Hl.1; rw [hlen] at this; word
  wp_auto
  wp_if_destruct
  rotate_left
  · exact absurd h8 Hif
  rw [show bs = bs ++ [] from (List.append_nil bs).symm]
  wp_apply encoding.binary.wp_LittleEndian_Uint64_of wp_littleEndian_Uint64 buf bs dq [] hlen $$ [$Hb] as Hb
  simp only [List.append_nil]
  iapply HΦ
  iframe

end proof

end github_com.OffchainLabs.methodical_ssz.fv.perennial.go.checkpoint

end Perennial

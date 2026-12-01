module

public import Prysm.Withdrawal.GeneratedDecodeAccept
public import Runtime.CopyModel
public import Runtime.BumpAllocatorVariants
public import Machine.WitnessHost
public import Prysm.Withdrawal.Code
public import Prysm.ValidatorIndex.Code

@[expose] public section

/-!
# Witness of `Decode.generated_accept` (Withdrawal decoder accept path)

Hand-written. It shows that the premises of the generated accept theorem `Prysm.Withdrawal.Decode.generated_accept` are
satisfiable. Host: data labels, the Go 1.26.10 `(*v1.Withdrawal).UnmarshalSSZ` (index 9),
`(*primitives.ValidatorIndex).UnmarshalSSZ` (124), the 1-byte bump `runtime.makeslice` (187, `bump_makeslice1`)
and `MemmoveGrowsliceModel` (193, `model_memmove`).
One memory block at `0x10000`: bump pointer, writeBarrier word, the 20-byte heap, guard word, the 44 input
bytes, the 88-byte receiver (`state`, Index, ValidatorIndex, Address header with old pointer word `oP` and
len = cap = 0, Amount, then `unknownFields` + `sizeCache` + padding = 32 bytes; `prysm/ir/ir-mainnet.json` gc
amd64 layout), the 16-byte callee block (`S = 8`), the callee return slot, the argument area, the frame and the
caller's slots (rsp = 0x1011c). The frame `R` is the untouched receiver tail (32 bytes) and the untouched frame
bytes rsp − 64 … rsp − 49 (16) and rsp − 24 … rsp − 9 (16). For every input and every old pointer word every
premise holds and the decoder returns nil. The receiver is a Go value of `v1.Withdrawal`.
-/

open Machine Runtime Machine.Witness Codec

namespace Prysm.Withdrawal.Witness.GeneratedDecodeAccept

set_option maxRecDepth 100000

def dataLabels : Program :=
  [.label "runtime.modelBumpPointer", .label "pad1", .label "pad2", .label "pad3", .label "pad4", .label "pad5",
   .label "pad6", .label "pad7", .label "runtime.writeBarrier"]

def program : Program := dataLabels ++ Code.unmarshalSSZ ++ Prysm.ValidatorIndex.Code.unmarshalSSZ ++ BumpMakeslice1 ++ MemmoveGrowsliceModel

theorem program_length : program.length = 219 := by rfl

instance host : Host := mkHost program (by rw [program_length]; decide)

theorem host_program_eq : Host.prog = program := rfl

theorem placed_at_9 : Code.unmarshalSSZ.IsInfixAt Host.prog 9 :=
  infixAt_of dataLabels (Prysm.ValidatorIndex.Code.unmarshalSSZ ++ BumpMakeslice1 ++ MemmoveGrowsliceModel) (by simp [host_program_eq, program, List.append_assoc]) rfl
theorem placed_at_124 : Prysm.ValidatorIndex.Code.unmarshalSSZ.IsInfixAt Host.prog 124 :=
  infixAt_of (dataLabels ++ Code.unmarshalSSZ) (BumpMakeslice1 ++ MemmoveGrowsliceModel)
    (by simp [host_program_eq, program, List.append_assoc]) (by rfl)
theorem placed_at_187 : BumpMakeslice1.IsInfixAt Host.prog 187 :=
  infixAt_of (dataLabels ++ Code.unmarshalSSZ ++ Prysm.ValidatorIndex.Code.unmarshalSSZ) MemmoveGrowsliceModel
    (by simp [host_program_eq, program, List.append_assoc]) (by rfl)
theorem placed_at_193 : MemmoveGrowsliceModel.IsInfixAt Host.prog 193 :=
  infixAt_of (dataLabels ++ Code.unmarshalSSZ ++ Prysm.ValidatorIndex.Code.unmarshalSSZ ++ BumpMakeslice1) []
    (by simp [host_program_eq, program, List.append_assoc]) (by rfl)

theorem labels_fresh_at_9 : LabelsFresh Code.unmarshalSSZ 9 := labelsFresh_of (by rw [host_program_eq]; decide)
theorem labels_fresh_at_124 : LabelsFresh Prysm.ValidatorIndex.Code.unmarshalSSZ 124 := labelsFresh_of (by rw [host_program_eq]; decide)
theorem labels_fresh_at_193 : LabelsFresh MemmoveGrowsliceModel 193 := labelsFresh_of (by rw [host_program_eq]; decide)
theorem labels_fresh_at_187 : ∀ i < 187, Host.prog[i]? ≠ some (.label "runtime.makeslice") :=
  notLabel_of (by rw [host_program_eq]; decide)

theorem label_bump_pointer : label "runtime.modelBumpPointer" = 0x10000 :=
  mk_label program _ 0 _ (by simp [program, dataLabels]) (by simp [programLabels])

theorem label_write_barrier : label "runtime.writeBarrier" = 0x10008 :=
  mk_label program _ 8 _ (by simp [program, dataLabels]) (by decide)

abbrev zeros (k : Nat) : List UInt8 := List.replicate k 0
abbrev zero_word_bytes : List UInt8 := Int.toBytes 8 (0 : UInt64).toBitVec.toInt

/-- bump pointer (→ 0x1000c) · writeBarrier · heap (20) · guard · input (44: Index, ValidatorIndex, Address,
Amount) · receiver (88: state, Index, ValidatorIndex, Address `oP`/0/0, Amount, tail 32) · callee block (16) ·
callee return slot · argument area (24) · frame gap (16) · error spills (2 × 8) · slice pointer save · frame
rest (16) · saved rbp · return slot · spill rax · spill rbx. -/
def block (in0 in1 addr in3 oP : List UInt8) : List UInt8 :=
  Int.toBytes 8 (0x1000c : BitVec 64).toInt ++ ([0, 0, 0, 0] ++ (zeros 20 ++ (zero_word_bytes ++ (in0 ++ (in1 ++ (addr ++ (in3 ++ (zeros 8 ++ (zeros 8 ++ (zeros 8 ++ (oP ++ (zeros 8 ++ (zeros 8 ++ (zeros 8 ++ (zeros 32 ++ (zeros 16 ++ (zeros 8 ++ (zeros 8 ++ (zeros 8 ++ (zeros 8 ++ (zeros 16 ++ (zeros 8 ++ (zeros 8 ++ (zeros 8 ++ (zeros 16 ++ (zeros 8 ++ (zero_word_bytes ++ (zeros 8 ++ zeros 8))))))))))))))))))))))))))))

def mem (in0 in1 addr in3 oP : List UInt8) : DataMem :=
  (block in0 in1 addr in3 oP).At (0x10000 : BitVec 64)

def initial_state (in0 in1 addr in3 oP : List UInt8) (zmms : RegZmms) (flags : StatusFlags) : MachineData :=
  ⟨⟨0x10054, 0x10028, 44, 0, 0, 44, 0x1011c, 0, 0, 0, 0, 0, 0, 0, 0x10010, 0⟩, zmms, flags,
    mem in0 in1 addr in3 oP⟩

/-- The frame of the witness: the receiver tail and the two untouched frame ranges. -/
def frame_rest : DataMem → Prop :=
  Eq ((zeros 32).At (0x1008c : BitVec 64)) ⋆ Eq ((zeros 16).At (0x100dc : BitVec 64)) ⋆ Eq ((zeros 16).At (0x10104 : BitVec 64))

theorem lift_heap {X : DataMem → Prop} {m : DataMem}
    (h : (Eq ((Int.toBytes 8 (0x1000c : BitVec 64).toInt).At (0x10000 : BitVec 64))
      ⋆ (Eq ((zeros 20).At (0x1000c : BitVec 64)) ⋆ X)) m) : (bumpHeap 20 ⋆ X) m := by
  rw [← Std.ExtHashMap.sep_assoc] at h
  exact sep_mono_left (fun m hm => ⟨0x1000c, by decide, by rw [label_bump_pointer]; exact hm⟩) h

set_option maxHeartbeats 16000000 in
/-- **Non-vacuity of `Decode.generated_accept`** (its premises are satisfiable). -/
theorem runs (in0 in1 addr in3 oP : List UInt8) (hin0 : in0.length = 8)
    (hin1 : in1.length = 8) (haddr : addr.length = 20) (hin3 : in3.length = 8)
    (h1 : oP.length = 8)
    (zmms : RegZmms) (flags : StatusFlags) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Int64.ofBitVec (0 : UInt64).toBitVec ∧ st.data.regs.rax = 0 ∧ st.data.regs.rbx = 0)
      ⟨initial_state in0 in1 addr in3 oP zmms flags, Host.addrOf 9⟩ :=
  eventually_mono (Decode.generated_accept 9 placed_at_9 labels_fresh_at_9 124 placed_at_124 labels_fresh_at_124
    in0 in1 addr in3 hin0 hin1 haddr hin3 (initial_state in0 in1 addr in3 oP zmms flags)
    0 0 (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) (zeros 8)
    (zeros 8) (zeros 8) oP (zeros 8) (zeros 8) (zeros 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h1 rfl rfl rfl
    frame_rest 8 (by decide) rfl bumpHeap 20
    (by
      have H : Eq ((block in0 in1 addr in3 oP).At (0x10000 : BitVec 64))
        (mem in0 in1 addr in3 oP) := rfl
      witness_split [hin0, hin1, haddr, hin3, h1]
      rw [Std.ExtHashMap.sep_comm_l (Eq (([0, 0, 0, 0] : List UInt8).At _)) (Eq ((zeros 20).At _))] at H
      have H2 := lift_heap H
      simp only [initial_state, frame_rest, zero_word_bytes, label_write_barrier, UInt64.toBitVec_ofNat, Int64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat,
        BitVec.reduceAdd, BitVec.reduceSub] at H2 ⊢
      sep_perm H2)
    (by simp [initial_state]) rfl (Nat.le_refl _) (bump_makeslice1 187 placed_at_187 labels_fresh_at_187 _) (model_memmove 193 placed_at_193 labels_fresh_at_193 _))
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

/-- Zero input with a fresh `&Withdrawal{}` (nil slice); a representative input with a non-nil old pointer word;
all-0xff input. -/
example (z' : RegZmms) (f : StatusFlags) :=
  runs (zeros 8) (zeros 8) (zeros 20) (zeros 8) (zeros 8) rfl rfl rfl rfl rfl z' f
example (z' : RegZmms) (f : StatusFlags) :=
  runs (Int.toBytes 8 0x0123456789abcdef) (Int.toBytes 8 7) ((List.range 20).map (fun i => UInt8.ofNat i))
    (Int.toBytes 8 0x40) (Int.toBytes 8 0x20000)
    (by decide) (by decide) rfl (by decide) (by decide) z' f
example (z' : RegZmms) (f : StatusFlags) :=
  runs (List.replicate 8 0xff) (List.replicate 8 0xff) (List.replicate 20 0xff) (List.replicate 8 0xff)
    (List.replicate 8 0xff) rfl rfl rfl rfl rfl z' f

end Prysm.Withdrawal.Witness.GeneratedDecodeAccept

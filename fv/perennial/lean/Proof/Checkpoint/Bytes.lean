/-
The link between the goose byte model (`List w8`, `leToU64`) and EthLib (`Array UInt8`, `readUint`,
`deserialize`) for the Prysm `Checkpoint` description `Prysm.Checkpoint.desc`.
-/
import Prysm.Checkpoint.Spec
import Perennial.Std.Word.LittleEndian

namespace Perennial.CheckpointBytes

open EthLib.Serialization.Ssz

/-- The Go byte slice contents as an EthLib byte array. -/
def toBytes (l : List w8) : Array UInt8 := (l.map UInt8.ofBitVec).toArray

theorem toBytes_size (l : List w8) : (toBytes l).size = l.length := by simp [toBytes]

/-- EthLib `readUint` on the converted bytes is Perennial's little-endian `combine`. -/
theorem readUint_toBytes (l : List w8) (w s : Nat) :
    readUint (toBytes l) s w = LittleEndian.combine ((l.drop s).take w) := by
  induction w generalizing s with
  | zero => simp [readUint, LittleEndian.combine]
  | succ w ih =>
    rw [readUint, ih (s + 1)]
    by_cases hs : s < l.length
    · rw [List.drop_eq_getElem_cons hs, List.take_succ_cons, LittleEndian.combine]
      simp [toBytes, hs]
    · have h1 : l.drop s = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : l.drop (s + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [toBytes, h1, h2, LittleEndian.combine, hs]

/-- For 40 input bytes, EthLib decodes the epoch from the first 8 bytes (as `leToU64`) and the
root as the other 32 bytes. -/
theorem deserialize_ok (bs : List w8) (h : bs.length = 40) :
    deserialize Prysm.Checkpoint.desc (toBytes bs) =
      .ok (.seq [.uint (leToU64 (bs.take 8)).toNat, .bytes (toBytes (bs.drop 8))]) := by
  have hsz : (toBytes bs).size = 40 := by rw [toBytes_size, h]
  have r8 : LittleEndian.combine (bs.take 8) < 2 ^ 64 := by
    have := LittleEndian.combine_bound (bs.take 8); simp [h] at this; exact this
  have hr : readUint (toBytes bs) 0 8 = LittleEndian.combine (bs.take 8) := by
    rw [readUint_toBytes]; simp
  let g : Prysm.Checkpoint.SszValue :=
    ⟨UInt64.ofNat (readUint (toBytes bs) 0 8), ⟨(toBytes bs).extract 8 40, by simp [hsz]⟩⟩
  have e : toBytes bs = Prysm.Checkpoint.SszValue.encode g := by
    have r8' : readUint (toBytes bs) 0 8 < 2 ^ 64 := by rw [hr]; exact r8
    simp only [g, Prysm.Checkpoint.SszValue.encode, UInt64.toNat_ofNat_of_lt' r8',
      uintBytes_readUint_slice (toBytes bs) 0 8 (by omega)]
    rw [Array.extract_append_extract, show min 0 8 = 0 from rfl, show max 8 40 = (toBytes bs).size by omega]
    simp
  rw [e, Prysm.Checkpoint.SszValue.roundtrip g]
  have hroot : (toBytes bs).extract 8 40 = toBytes (bs.drop 8) := by
    apply Array.ext
    · simp [toBytes, h]
    · intro i h1 h2; simp [toBytes] at h1 h2 ⊢
  have hep : (UInt64.ofNat (readUint (toBytes bs) 0 8)).toNat = (leToU64 (bs.take 8)).toNat := by
    rw [hr, leToU64_unseal, leToU64Def, BitVec.toNat_ofNat, UInt64.toNat_ofNat_of_lt' r8,
      Nat.mod_eq_of_lt r8]
  simp only [Prysm.Checkpoint.SszValue.toValue, g, hep, hroot]

/-- For any other length, EthLib rejects. -/
theorem deserialize_err (bs : List w8) (h : bs.length ≠ 40) :
    ∃ e, deserialize Prysm.Checkpoint.desc (toBytes bs) = .error e :=
  Prysm.Checkpoint.SszValue.spec_rejects _ (by rw [toBytes_size]; exact h)

end Perennial.CheckpointBytes

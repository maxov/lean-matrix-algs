module
public import Algorithms.Machine.Algebraic.WordSum
public import Algorithms.Machine.Algebraic.Literal

/-! Static record entries parameterized by runtime word operands.
Each entry needs at most two scratch registers. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {ι : Type*} {r w : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {less : K → K → Option Bool} {s : Data (model K less) r}

inductive Entry (ι : Type*) where
  | word (offset : ℕ) (terms : List ι)
  | literal (q : ℚ)
  | scale (q : ℚ) (i : ι)

structure Template (ι : Type*) (r : ℕ) where
  ptr : Fin r
  one : Fin r
  acc : Fin r
  tmp : Fin r
  src : ι → Fin r
  distinct : [ptr,one,acc,tmp].Nodup
  free : ∀ i, src i ∉ [ptr,acc,tmp]

namespace Entry

def value (K : Type*) [Field K] (v : ι → ℕ) : Entry ι → ℕ ⊕ K
  | .word a is => .inl (a+(is.map v).sum)
  | .literal q => .inr q
  | .scale q i => .inr ((q : K)*v i)

def cost : Entry ι → ℕ
  | .word _ is => 1+is.length
  | .literal _ => 1
  | .scale _ _ => 3

def compute (u : Template ι r) : Entry ι → Code (model K less) r
  | .word a is => .seq (.op (.const u.acc (.word a))) (wordSum u.acc (is.map u.src))
  | .literal q => .op (.const u.acc (.rational q))
  | .scale q i => .seq (.op (.const u.acc (.rational q))) <|
      .seq (.op (.alu .toField u.tmp ![u.src i])) (.op (.alu .mul u.acc ![u.acc,u.tmp]))

theorem compute_spec [CharZero K] (u : Template ι r) (v : ι → ℕ) (e : Entry ι)
    (input : ∀ i, s.regs (u.src i) = .inl (v i)) (fit : ∀ i, v i < 2^w)
    (valid : admissible w (e.value K v) = true) :
    ∃ t, Exec w (compute u e) s t e.cost ∧
      t.regs u.acc = e.value K v ∧ Frame {u.acc,u.tmp} ∅ s t := by
  have free (i) : u.src i ≠ u.acc := by have := u.free i; simp_all
  have save (d : Data (model K less) r) (x) : Frame {u.acc,u.tmp} ∅ d (d.set u.acc x) :=
    (Frame.set ..).mono (by simp) le_rfl
  cases e with
  | word a is =>
    simp only [value,admissible,decide_eq_true_eq] at valid
    have go := exec_word (s := s) (dst := u.acc) (by omega : a < 2^w)
    obtain ⟨t,run,out,fr⟩ := wordSum_spec (s := s.set u.acc (.inl a)) (dst := u.acc)
      is u.src v (n := a) (by simp [Data.set])
      (fun i => (Function.update_of_ne (free i) _ _).trans (input i)) free valid
    exact ⟨t,go.seq run,out,(save ..).trans (fr.mono (by simp) le_rfl)⟩
  | literal q =>
    exact ⟨_,exec_rational w q,by simp [Data.set,value],save ..⟩
  | scale q i =>
    have diff : u.acc ≠ u.tmp := by have := u.distinct; simp_all
    let d := s.set u.acc (.inr (q : K))
    let t := d.set u.tmp (.inr (v i : K))
    have conv := exec_toField (s := d) (dst := u.tmp) (a := u.src i)
      ((Function.update_of_ne (free i) _ _).trans (input i)) (fit i)
    have mul := exec_mul (s := t) (dst := u.acc) (a := u.acc) (b := u.tmp)
      (x := (q : K)) (y := (v i : K)) (w := w)
      (by simp [t,d,Data.set,diff]) (by simp [t,Data.set])
    exact ⟨_,(exec_rational w q).seq (conv.seq mul),by simp [Data.set,value],
      (save ..).trans (((Frame.set ..).mono (by simp) le_rfl).trans (save ..))⟩

end Entry
end RAMLib.Algebraic.Record

module
public import Algorithms.Machine.Record.Writer

/-! Repeat a fixed register record until the write cursor reaches the
end of its slice. The record may contain both field elements and words. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p n : ℕ} {s : Data (model K less) r} {ptr one stop : Fin r}
    {vs : List (ℕ ⊕ K)} {is : List (Fin r)}

def copies {α : Type*} (n : ℕ) (xs : List α) := (List.replicate n xs).flatten

theorem copies_succ {α : Type*} (n : ℕ) (xs : List α) :
    copies (n+1) xs = xs ++ copies n xs := by simp [copies,List.replicate_succ]

@[simp] theorem copies_length {α : Type*} (n : ℕ) (xs : List α) :
    (copies n xs).length = n*xs.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_get {α : Type*} {xs : List α} {i : ℕ} (hi : i < (copies n xs).length)
    (pos : 0 < xs.length) : (copies n xs)[i] = xs[i%xs.length]'(Nat.mod_lt i pos) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    simp only [copies_succ] at hi ⊢
    by_cases lt : i < xs.length
    · rw [List.getElem_append_left lt]
      simp only [Nat.mod_eq_of_lt lt]
    rw [List.getElem_append_right (by omega),ih]
    have eq := Nat.add_mod_right (i-xs.length) xs.length
    rw [Nat.sub_add_cancel (by omega)] at eq
    simp only [← eq]

theorem repeat_spec (hp : s.regs ptr = .inl p) (ho : s.regs one = .inl 1)
    (endAt : s.regs stop = .inl (p+n*is.length))
    (sep : one ≠ ptr) (ne : stop ≠ ptr) (free : ptr ∉ is) (pos : 0 < is.length)
    (fit : p+n*is.length < 2^w) (regs : is.map s.regs = vs) (valid : Valid w vs) :
    ∃ t, ExecWithin w (.loop (belowLength ptr stop) (emit ptr one is)) s t
        (n*(2*is.length+2)+2) ∧
      t.regs ptr = .inl (p+n*is.length) ∧ OutputsSlice t.mem p (copies n vs) ∧
      (∀ j, j ≠ ptr → t.regs j = s.regs j) ∧
      ∀ j, j < p ∨ p+n*is.length ≤ j → t.mem j = s.mem j := by
  induction n generalizing p s with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at endAt fit ⊢
    exact ⟨s,.loop_exit ((wordLt_eval fit fit hp endAt).trans (by simp)),hp,
      by simp [OutputsSlice,copies],fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    rw [show p+(n+1)*is.length = p+is.length+n*is.length by rw [Nat.succ_mul]; omega] at fit endAt ⊢
    rw [Nat.succ_mul]
    have test := wordLt_eval (by omega) fit hp endAt
    obtain ⟨d,e,ptr',data,keep,same⟩ := emit_spec is hp ho sep free (by omega) regs valid
    have vals : is.map d.regs = vs := (List.map_congr_left (fun i hi =>
      keep i (by rintro rfl; contradiction))).trans regs
    obtain ⟨t,go,last,tail,f,g⟩ := ih ptr' ((keep _ sep).trans ho)
      ((keep _ ne).trans endAt) fit vals
    have size : vs.length = is.length := by rw [← regs,List.length_map]
    rw [copies_succ]
    refine ⟨t,?_,last,joinSlices (keepSlice data.slice (fun j _ hj => g j (by omega)))
      (by rw [size]; exact tail),fun i hi => (f i hi).trans (keep i hi),
      fun i hi => (g i (by omega)).trans (same i (by omega))⟩
    exact (Cslib.Program.ExecWithin.loop_iter (test.trans (congrArg some
      (decide_eq_true (by omega)))) e.within go).mono (by omega)

end RAMLib.Algebraic.Record

module
public import Algorithms.Machine.Record.Build

/-! Compose block writers by concatenating their output slices and
adding their costs. Each block may only modify its own output cells.
The state predicate carries values needed by later blocks. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi b c : ℕ} {ptr : Fin r} {I : Data (model K less) r → Prop}
    {xs ys : List (ℕ ⊕ K)} {f g : Code (model K less) r}

def Writer (w : ℕ) (ptr : Fin r) (lo hi : ℕ) (I : Data (model K less) r → Prop)
    (f : Code (model K less) r) (xs : List (ℕ ⊕ K)) (b : ℕ) :=
  ∀ p s, lo ≤ p → p+xs.length ≤ hi → I s → s.regs ptr = .inl p →
    ∃ t, ExecWithin w f s t b ∧ I t ∧ t.regs ptr = .inl (p+xs.length) ∧
      OutputsSlice t.mem p xs ∧ ∀ j, j < p ∨ p+xs.length ≤ j → t.mem j = s.mem j

theorem Writer.seq (h : Writer w ptr lo hi I f xs b) (k : Writer w ptr lo hi I g ys c) :
    Writer w ptr lo hi I (.seq f g) (xs ++ ys) (b+c) := by
  intro p s low room start pos
  rw [List.length_append,← Nat.add_assoc] at room ⊢
  obtain ⟨d,run,ok,cur,head,fr⟩ := h p s low (by omega) start pos
  obtain ⟨t,rest,inv,last,tail,keep⟩ := k _ d (by omega) room ok cur
  exact ⟨t,run.seq rest,inv,last,joinSlices (keepSlice head (fun j _ hj => keep j (.inl hj))) tail,
    fun j hj => (keep j (by omega)).trans (fr j (by omega))⟩

theorem Writer.emit {one : Fin r} {is : List (Fin r)} (wide : hi < 2^w)
    (ne : one ≠ ptr) (free : ptr ∉ is)
    (read : ∀ s, I s → s.regs one = .inl 1 ∧ is.map s.regs = xs)
    (valid : Valid w xs)
    (stable : ∀ s t, I s → (∀ i, i ≠ ptr → t.regs i = s.regs i) →
      (∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) → I t) :
    Writer w ptr lo hi I (Record.emit ptr one is) xs (2*is.length) := by
  intro p s low room start pos
  obtain ⟨inc,regs⟩ := read s start
  have eq : xs.length = is.length := by rw [← regs,List.length_map]
  rw [eq] at room ⊢
  obtain ⟨t,run,out,data,keep,fr⟩ := emit_spec is pos inc ne free (by omega) regs valid
  exact ⟨t,run.within,stable s t start keep (fun j hj => fr j (by omega)),out,data.slice,fr⟩

end RAMLib.Algebraic.Record

module
public import Algorithms.Machine.Algebraic.Vector
public import Algorithms.Machine.Record.Fold

/-! Concatenate variable-length output fragments. A fragment advances
one cursor and keeps the data invariant for later fragments. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi b c : ℕ} {dst : Fin r} {xs ys : List (ℕ ⊕ K)}
    {I : Data (model K less) r → Prop} {u v : Code (model K less) r}

def Emits (w lo hi : ℕ) (dst : Fin r) (I : Data (model K less) r → Prop)
    (u : Code (model K less) r) (xs : List (ℕ ⊕ K)) (b : ℕ) :=
  ∀ p s, I s → s.regs dst = .inl p → lo ≤ p → p+xs.length ≤ hi →
    ∃ t, ExecWithin w u s t b ∧ I t ∧ t.regs dst = .inl (p+xs.length) ∧
      OutputsSlice t.mem p xs ∧ ∀ j, j < p ∨ p+xs.length ≤ j → t.mem j = s.mem j

theorem Emits.seq (left : Emits w lo hi dst I u xs b) (right : Emits w lo hi dst I v ys c) :
    Emits w lo hi dst I (.seq u v) (xs++ys) (b+c) := by
  intro p s inv cur base fit
  rw [List.length_append,← Nat.add_assoc] at fit ⊢
  obtain ⟨d,first,ready,next,head,keep⟩ := left p s inv cur base (by omega)
  obtain ⟨t,last,done,out,tail,rest⟩ := right _ d ready next (by omega) fit
  exact ⟨t,first.seq last,done,out,joinSlices (keepSlice head (fun j _ hj => rest j (.inl hj))) tail,
    fun j hj => (rest j (by omega)).trans (keep j (by omega))⟩

end RAMLib.Algebraic.Record

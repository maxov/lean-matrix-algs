import Applications.Cut.Nonuniform.Trial.Fold

/-! Write one vertex score and advance the destination index. -/
namespace SC.TrialRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat)

variable {n w p q r i j t : ℕ} {s a b : X} {d : Fin n → Fin n → ℚ}
    {v : Fin n → ℚ} {σ : Index d → Bool} {x : Fin n} {u : Index d} {z : ℚ}

def write : Prog :=
  .seq (storeAt 37 39 34 35) (.op (.alu .wordAdd 35 ![35,29]))

theorem write_spec (dst : s.regs 34 = .inl p) (idx : s.regs 35 = .inl i)
    (out : s.regs 37 = .inr z) (one : s.regs 29 = .inl 1) (fit : p+i+1 < 2^w) :
    ∃ a, Exec w write s a 3 ∧ a.regs 35 = .inl (i+1) ∧
      a.mem (p+i) = .inr z ∧ ∀ j, j ≠ p+i → a.mem j = s.mem j := by
  refine ⟨_,thenDo 1 (exec_storeFieldAt dst idx (by omega) (by decide) out)
    (exec_wordAdd (u := i) (v := 1) (by exact idx) (by exact one) (by omega)),
    rfl,Function.update_self ..,fun _ h => Function.update_of_ne h _ _⟩

def emit : Prog := .seq scalar write

theorem emit_spec (sep : Apart d r q p) (h : Rows s w r q p d v σ i a) (hi : i < n) :
    ∃ b, ExecWithin w emit a b (scalarCost d+3) ∧ Rows s w r q p d v σ (i+1) b := by
  let x : Fin n := ⟨i,hi⟩
  obtain ⟨b,run,value,f,away⟩ := scalar_spec (x := x) h.args h.row
  have live := h.args.keep (f.cut (by decide)) away
  have fit := live.room
  have rp := live.rp
  obtain ⟨c,put,idx,out,other⟩ := write_spec (w := w) live.dst
    ((f 35 (by decide) (by decide)).trans h.row) value live.one (by omega)
  have k : Stable b c 35 := stable put.within (by decide)
  obtain ⟨rs,qs⟩ := sep
  have live' := live.frame k
    (fun j hj => other _ (by unfold low MeshRAM.inner at rp; omega))
    (fun u => other _ (by omega)) (fun u => other _ (by omega))
  refine ⟨c,run.seq put.within,h.keep.trans ((f.cut (by decide)).trans k),live',idx,?_,?_⟩
  · intro y hy
    by_cases eq : y = x
    · subst y; exact out
    · have ne : y.val ≠ i := fun e => eq (Fin.ext e)
      exact (other _ (by omega)).trans ((away _ (Or.inr (by omega))).trans (h.done y (by omega)))
  · intro j hj lo
    exact (other _ (by omega)).trans ((away j hj).trans (h.rest _ hj (by omega)))

end SC.TrialRAM

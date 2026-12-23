import Applications.Cut.Nonuniform.Trial.Call

/-! An instruction bound that depends only on the distances, common
to every trial, even though register values depend on both sign blocks. -/
namespace SC.TrialRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat)

variable {n w p q r i j t : ℕ} {s a b : X} {d : Fin n → Fin n → ℚ}
    {v : Fin n → ℚ} {σ : Index d → Bool} {x : Fin n} {u : Index d} {z : ℚ}

def peak (d : Fin n → Fin n → ℚ) :=
  Finset.univ.sup (fun x => Finset.univ.sup (cost d x))

theorem cost_le (x : Fin n) (u : Index d) : cost d x u ≤ peak d :=
  (Finset.le_sup (f := cost d x) (Finset.mem_univ u)).trans
    (Finset.le_sup (f := fun y => Finset.univ.sup (cost d y)) (Finset.mem_univ x))

def total (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ) (σ : Index d → Bool) (x : Fin n) (j : ℕ) :=
  ∑ i ∈ Finset.range j, if h : i < (rationalScales d).card then term d v σ x ⟨i,h⟩ else 0

def add : Prog :=
  .seq (.op (.alu .add 37 ![37,9])) (.op (.alu .wordAdd 36 ![36,29]))

def step : Prog := .seq evaluate add

structure SumAt (s : X) (w r q p : ℕ) (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ)
    (σ : Index d → Bool) (x : Fin n) (i : ℕ) (a : X) : Prop where
  keep : Stable s a 36
  away : Away s a n
  args : Inputs a w r q p d v σ
  row : a.regs 35 = .inl x.val
  idx : a.regs 36 = .inl i
  acc : a.regs 37 = .inr (total d v σ x i)

theorem step_spec (h : SumAt s w r q p d v σ x i a) (hi : i < (rationalScales d).card) :
    ∃ b, ExecWithin w step a b (peak d+2) ∧ SumAt s w r q p d v σ x (i+1) b := by
  let u : Index d := ⟨i,hi⟩
  obtain ⟨b,run,val,keep,away⟩ := evaluate_spec (u := u) h.args h.row h.idx
  have cur := (keep 36 (by decide) (by decide)).trans h.idx
  have one := (keep 29 (by decide) (by decide)).trans h.args.one
  have acc := (keep 37 (by decide) (by decide)).trans h.acc
  have eq : total d v σ x (i+1) = total d v σ x i + term d v σ x u := by
    rw [total,Finset.sum_range_succ,dite_eq_left hi]
    rfl
  have tail : ∃ c, Exec w add b c 2 ∧ c.regs 36 = .inl (i+1) ∧
      c.regs 37 = .inr (total d v σ x (i+1)) := by
    have := h.args.fit
    rw [eq]
    exact ⟨_,thenDo 1 (exec_add acc val) (exec_wordAdd (u := i) (v := 1)
      (by exact cur) (by exact one) (by omega)),rfl,rfl⟩
  obtain ⟨c,last,idx,out⟩ := tail
  have f := Frame.scratch last.within {36,37} (by decide)
  have safe : Stable a c 36 := (keep.cut (by decide)).trans (stable last.within (by decide))
  have same : Away a c n := fun j hj => (congrFun f.mem_eq j).trans (away j hj)
  exact ⟨_,(run.mono (cost_le x u)).seq last.within,h.keep.trans safe,
    fun j hj => (same j hj).trans (h.away j hj),h.args.keep (safe.cut (by decide)) same,
    (safe 35 (by decide) (by decide)).trans h.row,idx,out⟩

end SC.TrialRAM

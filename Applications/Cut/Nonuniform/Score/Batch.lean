import Applications.Cut.Nonuniform.Score.Winner

/-! Compare rows in reverse order to implement the original right fold.
A tie at equal ratios goes to the earlier trial, regardless of threshold. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}
variable {m : ℕ} {F : Matrix (Fin m) (Fin n) ℚ}

def result (C D : Fin n → Fin n → ℚ) (F : Matrix (Fin m) (Fin n) ℚ) (i : ℕ) :=
  best C D (((List.finRange m).drop i).map fun j => rationalSweep C D (F j))

theorem result_step (i : Fin m) :
    result C D F i.val = better C D (rationalSweep C D (F i)) (result C D F (i.val+1)) := by
  rw [result,List.drop_eq_getElem_cons (by simp),List.map_cons,best]
  simp [result]

def point : Block :=
  .seq (.op (.alu .wordSub 21 ![21,1])) <| .seq (.op (.alu .wordMul 4 ![21,2]))
    (.op (.alu .wordAdd 4 ![22,4]))

def trial : Block := .seq point (.seq sweep select)
def batch : Block :=
  .seq (.op (.const 23 (.rational 0))) (.loop (belowLength 0 21) trial)

structure Trials (s : State) (w p q r : ℕ) (C D : Fin n → Fin n → ℚ)
    (F : Matrix (Fin m) (Fin n) ℚ) : Prop extends Weights s w p q C D where
  base : s.regs 22 = .inl r
  control : s.regs 0 = .inl 0
  zero : s.regs 8 = .inr 0
  fit : m < 2^w
  data : ArrayAt s w r (flat F)

theorem trial_spec (i : Fin m) (h : Trials s w p q r C D F)
    (idx : s.regs 21 = .inl (i.val+1)) (old : Winner s w C D (result C D F (i.val+1))) :
    ∃ d, ExecWithin w trial s d (3+(rowCost n+8)) ∧ d.regs 21 = .inl i.val ∧
      Winner d w C D (result C D F i.val) := by
  have A := h.cs.fit
  have R := h.data.fit
  have M := h.fit
  have le : i.val*n+n ≤ m*n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
  let b := ((s.set 21 (.inl i.val)).set 4 (.inl (i.val*n))).set 4 (.inl (r+i.val*n))
  have head : Exec w point s b 3 :=
    thenDo 2 (exec_wordSub idx h.one (by omega) (by omega)) <|
    thenDo 1 (exec_wordMul (i := i.val) (j := n) rfl (by exact h.size)
      (by omega) (by omega) (by omega)) (exec_wordAdd (v := i.val*n) (by exact h.base) rfl (by omega))
  have fr := Frame.scratch head.within {4,21} (by decide)
  have row : Row b w p q (r+i.val*n) C D (F i) := by
    refine ⟨h.toWeights.keep fr (by decide),rfl,by omega,fun j => ?_⟩
    have cell := h.data.cell (finProdFinEquiv (i,j))
    rw [flat_apply] at cell
    change s.mem (r+(j.val+n*i.val)) = _ at cell
    rw [fr.mem_eq,show r+i.val*n+j.val = r+(j.val+n*i.val) by ring,cell]
  obtain ⟨v,run,cur⟩ := row_spec row h.zero
  have safe := Frame.scratch run {3,10,11,12,13,14,15,16,17,18,19} (by decide)
  obtain ⟨d,pick,ans⟩ := select_spec ((safe.reg 8 (by decide)).trans h.zero)
    ((safe.reg 4 (by decide)).trans row.ptr) (row.data.keep safe.mem_eq)
    ((old.keep fr (by decide)).keep safe (by decide)) cur
  have keep := Frame.scratch pick {23,24,25,26} (by decide)
  rw [result_step i]
  exact ⟨_,head.within.seq (run.seq pick),
    (keep.reg 21 (by decide)).trans (safe.reg 21 (by decide)),ans⟩

def batchCost (n m : ℕ) := 1+(m*(3+(rowCost n+8)+2)+2)

theorem batch_spec (h : Trials s w p q r C D F) (idx : s.regs 21 = .inl m) :
    ∃ d, ExecWithin w batch s d (batchCost n m) ∧ Winner d w C D (result C D F 0) := by
  let I (i : ℕ) (a : State) := Trials a w p q r C D F ∧ i ≤ m ∧ a.regs 21 = .inl i ∧
    Winner a w C D (result C D F i)
  have start := exec_zero (w := w) (s := s) (dst := 23)
  have init : I m (s.set 23 (.inr 0)) := by
    refine ⟨⟨h.toWeights.keep (Frame.set ..) (by decide),h.base,h.control,h.zero,h.fit,
      ⟨h.data.fit,h.data.cell⟩⟩,le_rfl,idx,?_⟩
    rw [result,List.drop_eq_nil_of_le (by simp),List.map_nil,best]
    exact .empty rfl
  have iter (j : ℕ) (a : State) (inv : I j a) (pos : 0 < j) :
      ∃ k b, ExecWithin w trial a b (3+(rowCost n+8)) ∧ I k b ∧ k < j := by
    obtain ⟨t,le,atIndex,prev⟩ := inv
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨b,run,hb,pick⟩ := trial_spec ⟨j,le⟩ t atIndex prev
      have fr := Frame.scratch run {3,4,10,11,12,13,14,15,16,17,18,19,21,23,24,25,26} (by decide)
      exact ⟨j,b,run,⟨⟨t.toWeights.keep fr (by decide),(fr.reg 22 (by decide)).trans t.base,
        (fr.reg 0 (by decide)).trans t.control,(fr.reg 8 (by decide)).trans t.zero,t.fit,
        t.data.keep fr.mem_eq⟩,by omega,hb,pick⟩,by omega⟩
  obtain ⟨i,b,run,inv,stop⟩ := descend 0 21 (show 0 < 2^w from Nat.two_pow_pos _) id I
    (fun _ _ a => ⟨a.1.control,a.2.2.1,a.2.1.trans_lt h.fit⟩) init iter
  obtain rfl := Nat.eq_zero_of_le_zero stop
  exact ⟨b,start.within.seq run,inv.2.2.2⟩

end SC.Scores

import Applications.Discrepancy.Gaussian.Interpolation.Rows

/-! Advance by a full row after every power scan. The row-major
array starts at address 3, leaving room for the three header words. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
open Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def advance : Prog :=
  .seq (.op (.alu .wordAdd 9 ![9,33])) (.op (.alu .wordAdd 5 ![5,35]))

def fill : Prog :=
  .seq (.op (.const 5 (.word 0))) <| .seq (.op (.const 9 (.word 3))) <|
  .loop (belowLength 5 33) (.seq row advance)

structure Rows (s : X) (m i : ℕ) (t : X) : Prop where
  idx : t.regs 5 = .inl i
  ptr : t.regs 9 = .inl (3+i*m)
  high : High s t
  cells : ∀ j : Fin m, j.val < i → ∀ k : Fin m,
    t.mem (3+j.val*m+k.val) = .inr ((j.val:ℚ)^k.val)
  rest : UnchangedOutside s t 3 (i*m)

theorem nextRow_spec (fit : 3+m*m < 2^w) (one : s.regs 35 = .inl 1)
    (len : s.regs 33 = .inl m) (g : Rows s m i a) (lt : i < m) :
    ∃ t, Exec w (.seq row advance) a t (rowCost m+2) ∧ Rows s m (i+1) t := by
  have right : (i+1)*m ≤ m*m := Nat.mul_le_mul_right m lt
  rw [Nat.succ_mul] at right
  have endFit : 3+i*m+m < 2^w := by omega
  have l := (g.high 33 (by decide)).trans len
  have o := (g.high 35 (by decide)).trans one
  obtain ⟨t,run,h⟩ := row_spec g.idx g.ptr o l lt endFit
  have idx := (h.keep 5 (by decide)).trans g.idx
  have inc := exec_wordAdd (dst := 9) (w := w) ((h.keep 9 (by decide)).trans g.ptr)
    ((h.keep 33 (by decide)).trans l) endFit
  let b := (t.set 9 (.inl (3+i*m+m))).set 5 (.inl (i+1))
  have go : Exec w advance t b 2 :=
    thenDo 1 inc (exec_wordAdd (u := i) (v := 1) (by exact idx)
      (by exact (h.keep 35 (by decide)).trans o) (by omega))
  have f := Frame.scratch go.within {5,9} (by decide)
  refine ⟨_,run.seq go,rfl,?_,fun j hj => (f.reg j (by simp; omega)).trans
    ((h.keep j (Or.inr (Or.inr hj))).trans (g.high _ hj)),?_,?_⟩
  · rw [Nat.succ_mul,← Nat.add_assoc]; rfl
  · intro j hj k
    rw [f.mem_eq]
    by_cases eq : j.val = i
    · rw [eq]; exact h.cells k.val k.isLt
    have le : (j.val+1)*m ≤ i*m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at le
    exact (h.rest _ (Or.inl (by omega))).trans (g.cells j (by omega) k)
  · intro j hj
    rw [Nat.succ_mul] at hj
    exact (congrFun f.mem_eq _).trans ((h.rest j (by omega)).trans (g.rest j (by omega)))

def fillCost (m : ℕ) := 1+(1+(m*(rowCost m+2+2)+2))

theorem fill_spec (fit : gridEnd n < 2^w) (h : Header s n) :
    ∃ t, Exec w fill s t (fillCost (n+1)) ∧ ArrayAt t w 3 (flat (gridMatrix n)) ∧
      High s t ∧ UnchangedOutside s t 3 ((n+1)*(n+1)) := by
  let m := n+1
  change 3+m*m < 2^w at fit
  have dim := (Nat.le_mul_self m).trans_lt ((Nat.le_add_left ..).trans_lt fit)
  let a := (s.set 5 (.inl 0)).set 9 (.inl 3)
  have start : Rows s m 0 a := by
    refine ⟨rfl,by rw [zero_mul]; rfl,?_,fun _ hj => False.elim (by omega),fun _ _ => rfl⟩
    intro j hj
    simp [a,Data.set,show j ≠ 9 by omega,show j ≠ 5 by omega]
  obtain ⟨t,run,g⟩ := scanExact 5 33 dim (Rows s m)
    (fun _ _ g => ⟨g.idx,(g.high _ (by decide)).trans h.len⟩) start
    (fun _ _ g hi => nextRow_spec fit h.one h.len g hi)
  refine ⟨_,(exec_word (Nat.two_pow_pos w)).seq <| (exec_word (by omega : 3 < 2^w)).seq run,
    ⟨fit,?_⟩,g.high,g.rest⟩
  intro z
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [flat_apply,gridMatrix,vandermonde_apply]
  rw [show 3+(finProdFinEquiv (i,j)).val = 3+i.val*m+j.val by
    change 3+(j.val+m*i.val) = _; ring]
  exact g.cells i i.isLt j

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation

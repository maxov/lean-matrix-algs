import Algorithms.Cut.Nonuniform.Score.Theory.Minimum
import Algorithms.Matrix.RowMajor.Layout
import Algorithms.Machine.Rational.Transfer
import Algorithms.Machine.Memory.Scratch

/-! Simultaneous ordered-pair sums, including both directions even for
asymmetric weights. The two score comparisons decide whether to add. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense

abbrev Q := ordered ℚ
abbrev State := Data Q 28
abbrev Block := Code Q 28

variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}

def contribution (x y t a : ℚ) : ℚ := if t < x ↔ t < y then 0 else a

def partialCost (C : Fin n → Fin n → ℚ) (f : Fin n → ℚ) (t : ℚ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, if h : j < n*n then
    let i : Fin (n*n) := ⟨j,h⟩
    contribution (f i.divNat) (f i.modNat) t (C i.divNat i.modNat) else 0

theorem partial_step (i : Fin (n*n)) :
    partialCost C f t (i.val+1) = partialCost C f t i.val +
      contribution (f i.divNat) (f i.modNat) t (C i.divNat i.modNat) := by
  rw [partialCost,Finset.sum_range_succ,dite_eq_left i.isLt]
  rfl

theorem partial_end : partialCost C f t (n*n) = rationalCutCost C (rationalAbove f t) := by
  rw [partialCost,← Fin.sum_univ_eq_sum_range,← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  have pair (i j : Fin n) : ((finProdFinEquiv (i,j)).divNat,(finProdFinEquiv (i,j)).modNat) =
      (i,j) := finProdFinEquiv.symm_apply_apply (i,j)
  simp only [Fin.isLt,dite_true,Fin.eta,contribution,rationalCutCost,rationalAbove,
    Finset.mem_filter,Finset.mem_univ,true_and]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (pair i j)
  rw [h₁,h₂]

def addPair : Block :=
  .seq (loadAt 19 19 5 10) <| .seq (.op (.alu .add 14 ![14,19])) <|
  .seq (loadAt 19 19 6 10) (.op (.alu .add 15 ![15,19]))

def crossing : Block :=
  .branch (.test .lt ![13,11]) (.branch (.test .lt ![13,12]) .skip addPair)
    (.branch (.test .lt ![13,12]) addPair .skip)

theorem crossing_spec {x y a b c e : ℚ}
    (th : s.regs 13 = .inr t) (left : s.regs 11 = .inr x) (right : s.regs 12 = .inr y)
    (cc : s.regs 14 = .inr c) (dd : s.regs 15 = .inr e)
    (add : ∃ d, Exec w addPair s d 6 ∧ d.regs 14 = .inr (c+a) ∧ d.regs 15 = .inr (e+b)) :
    ∃ d, ExecWithin w crossing s d 9 ∧
      d.regs 14 = .inr (c + contribution x y t a) ∧
      d.regs 15 = .inr (e + contribution x y t b) := by
  obtain ⟨d,run,hc,hd⟩ := add
  have l := lt_eval w th left
  have r := lt_eval w th right
  by_cases i : t < x <;> by_cases j : t < y <;>
    simp [contribution,i,j] at l r ⊢
  · exact ⟨s,⟨2,by decide,.branch_pos l (.branch_pos r .skip)⟩,cc,dd⟩
  · exact ⟨d,⟨9,le_rfl,.branch_pos l (.branch_neg r run)⟩,hc,hd⟩
  · exact ⟨d,⟨9,le_rfl,.branch_neg l (.branch_pos r run)⟩,hc,hd⟩
  · exact ⟨s,⟨4,by decide,.branch_neg l (.branch_neg r .skip)⟩,cc,dd⟩

end SC.Scores

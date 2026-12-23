import Applications.Cut.Nonuniform.Batch.Run
import Applications.Cut.Nonuniform.Elimination.Theory.BatchScale
import Applications.Cut.Nonuniform.Mesh.Work

/-! The peak over the full batch is bounded independently of the
tape. The only height hypothesis concerns entries of the input Gram
matrix. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


def height (b : ℕ) := 8*b+30

structure Gram (a : Input) : Prop where
  symm : ∀ x y, a.A x y = a.A y x
  psd : ∀ f : Fin a.n → ℚ, 0 ≤ ∑ x, ∑ y, f x * a.A x y * f y
  small : ∀ x y, Small (a.A x y) (2^a.bits)

theorem peak_le (h : Gram a) (dim : a.n ≤ n) (bits : height a.bits ≤ n) :
    TrialRAM.peak (dist a) ≤ 1000*(n+1)^2 := by
  let d := dist a
  have raw := factor_height a.A h.symm h.psd h.small
  have sd (x y : Fin a.n) : Small (d x y) (2^n) :=
    (raw x y).mono (Nat.pow_le_pow_right (by decide) (by unfold height at bits; omega))
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro u _
  let r := Radii.atRank d u
  have sr : Small r (2^n) :=
    (radius_height raw u).mono (Nat.pow_le_pow_right (by decide) bits)
  have size : WeightRAM.size r ≤ 2*n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,two_mul,pow_add]
    have := Nat.mul_le_mul sr.1 sr.2
    have : 0 < 2^n*2^n := by positivity
    unfold WeightRAM.product
    omega
  have weight := (WeightRAM.bound r).trans
    (Nat.mul_le_mul_left 44 (Nat.pow_le_pow_left (Nat.succ_le_succ size) 2))
  have len := Nat.clog_le_of_le_pow (mesh_height sd sr)
  have depth : MeshRAM.levels d r x ≤ 4*n+1 :=
    Finset.sup_le (fun z _ => Nat.clog_le_of_le_pow (index_height sd sr (Radii.rank_pos u) x z))
  have grid : 17+(MeshRAM.evalCost d r x+1)+1 ≤
      96*(n*n+(2*n+1)+n*(4*n+1)+1) := by
    apply le_trans (MeshRAM.bound ⟨a.n,x,r,0,d⟩)
    exact Nat.mul_le_mul_left 96 (Nat.succ_le_succ
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul dim dim) len)
        (Nat.mul_le_mul dim depth)))
  change 2+(WeightRAM.cost r+7)+(4+(12+MeshRAM.evalCost d r x)+1) ≤ _
  simp only [Nat.succ_eq_add_one] at weight
  ring_nf at grid weight ⊢
  omega

theorem coordinates (a : Input) :
    (factor a.A).1 ≤ 3*a.n*GramRAM.width a.toInput := by
  have h := factor_size a.A
  rw [Fintype.card_fin,Fin.sort_univ] at h
  exact h.trans (Nat.mul_le_mul_left _ a.bound)

end SC.BatchRAM

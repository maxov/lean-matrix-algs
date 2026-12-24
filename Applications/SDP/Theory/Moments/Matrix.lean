import Applications.SDP.Theory.Moments.Support
import Algorithms.Solvers.SDP.Theory.Maximize
import Algorithms.Solvers.SDP.Theory.Form

/-! The matrix maps each nonconstant product to one free coordinate.
Equal Boolean monomials therefore share one moment. Repeated rows are
removed before building the SDP, so zero moments give the identity. -/
namespace MatrixAlgorithms.SDP.Moments
open Ellipsoid Matrix
open scoped symmDiff
variable {n : ℕ} (s : Supports n)

abbrev Index (s : Supports n) := Fin s.dedup.length
abbrev Values (s : Supports n) (K : Type) := Fin (products s).length → K

def linear (a : Finset (Fin n)) : Form (products s).length :=
  (if a = ∅ then 1 else 0, fun k => if (products s).get k = a then 1 else 0)

theorem linear_empty : linear s ∅ = Form.const 1 := by
  refine Prod.ext (by simp [linear, Form.const]) (funext fun k => ?_)
  exact ite_eq_right (mem_product k).2

theorem linear_get (k : Fin (products s).length) :
    linear s ((products s).get k) = Form.coord k := by
  refine Prod.ext (ite_eq_right (mem_product k).2) (funext fun i => ?_)
  simp only [linear, Form.coord, Pi.single_apply, (products_nodup s).get_inj_iff]

def pair (i j : Index s) := s.dedup.get i ∆ s.dedup.get j

theorem pair_mem (i j : Index s) (h : i ≠ j) : pair s i j ∈ products s := by
  refine mem_products.mpr ⟨⟨_,List.mem_dedup.mp (s.dedup.get_mem i),
    _,List.mem_dedup.mp (s.dedup.get_mem j),rfl⟩,?_⟩
  simpa only [pair, ne_eq, Finset.symmDiff_eq_empty, (List.nodup_dedup s).get_inj_iff] using h

theorem exists_pair (k : Fin (products s).length) :
    ∃ i j, pair s i j = (products s).get k := by
  obtain ⟨⟨i,j,e⟩,_⟩ := mem_product k
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp (List.mem_dedup.mpr (s.get_mem i))
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp (List.mem_dedup.mpr (s.get_mem j))
  exact ⟨a,b,by rw [pair,ha,hb,e]⟩

def entry (i j : Index s) := linear s (pair s i j)

theorem symmetric (i j : Index s) : entry s j i = entry s i j := by
  rw [entry,entry,pair,pair,symmDiff_comm]

@[simp] theorem entry_diag (i : Index s) : entry s i i = Form.const 1 := by
  simp [entry,pair,linear_empty]

theorem entry_off {i j : Index s} (h : i ≠ j) :
    ∃ k, entry s i j = Form.coord k := by
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (pair_mem s i j h)
  exact ⟨k,by rw [entry, ← hk, linear_get]⟩

def block (s : Supports n) := Form.block (entry s) (symmetric s)

def system (s : Supports n) : System (products s).length := [block s]

noncomputable def matrix (x : Values s ℝ) : Block s.dedup.length ℝ :=
  Matrix.of fun i j => Form.val (entry s i j) x

def Feasible (x : Values s ℝ) := (matrix s x).PosSemidef

@[simp] theorem feasible_iff (x : Values s ℝ) :
    System.Feasible (system s) x ↔ Feasible s x := by
  simp [System.Feasible,system,block,Pencil.Feasible,Form.block_value,Feasible,matrix]

@[simp] theorem matrix_diag (x : Values s ℝ) (i : Index s) : matrix s x i i = 1 := by
  simp [matrix]

theorem matrix_get (x : Values s ℝ) (k : Fin (products s).length) :
    ∃ i j, matrix s x i j = x k := by
  obtain ⟨i,j,h⟩ := exists_pair s k
  exact ⟨i,j,by simp only [matrix, Matrix.of_apply, entry, h, linear_get, Form.val_coord]⟩

@[simp] theorem matrix_zero : matrix s 0 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · obtain ⟨k,hk⟩ := entry_off s h
    simp [matrix,hk,h]

theorem seed : System.Margin (system s) 1 0 := by
  simp [System.Margin,system,block,Pencil.Margin,Form.block_value]
  change (matrix s 0 - 1).PosSemidef
  rw [matrix_zero,sub_self]
  exact PosSemidef.zero

theorem bounded {x : Values s ℝ} (h : Feasible s x) : InBox 1 x := by
  intro k
  obtain ⟨i,j,e⟩ := matrix_get s x k
  have sym := h.isHermitian.apply i j
  have plus := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have minus := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial,add_dotProduct,sub_dotProduct,mulVec_add,mulVec_sub,
    dotProduct_add,dotProduct_sub,single_dotProduct,mulVec_single,MulOpposite.op_one,
    one_smul,one_mul,Matrix.col_apply,matrix_diag] at plus minus sym
  rw [abs_le]
  constructor <;> linarith only [plus,minus,sym,e]

def radius (s : Supports n) : ℚ := (products s).length + 1

theorem radius_pos : 0 < radius s := by unfold radius; positivity

theorem outer : OuterBound (System.Feasible (system s)) (radius s) := by
  intro x hx
  have le := bounded s ((feasible_iff s x).mp hx)
  calc
    _ ≤ ∑ _ : Fin (products s).length, (1:ℝ)^2 := Finset.sum_le_sum fun i _ => by
      rw [←sq,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le i) 2
    _ ≤ _ := by
      simp [radius]
      nlinarith [Nat.cast_nonneg (α := ℝ) (products s).length]

end MatrixAlgorithms.SDP.Moments

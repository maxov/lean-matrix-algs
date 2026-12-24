import Algorithms.Solvers.SDP.Theory.Maximize
import Algorithms.Solvers.SDP.Theory.Form

/-! A symmetric matrix with some entries fixed. Using a full square
array and taking the symmetric part leaves a full-dimensional search
space even when a graph prescribes zero entries or fixes the diagonal.
The extra coordinate bounds follow from positivity and a trace bound. -/
namespace MatrixAlgorithms.SDP
open Ellipsoid Matrix Form

structure Pattern (n : ℕ) where
  free : Fin n → Fin n → Bool
  symm : ∀ i j, free j i = free i j
  diag : ℚ
  bound : ℚ

namespace Pattern
variable {n : ℕ} (P : Pattern n)

abbrev Array (n : ℕ) (K : Type) := Fin (n*n) → K

def field (i j : Fin n) : Fin (n*n) := finProdFinEquiv (i,j)

def flatten (M : Block n ℝ) : Array n ℝ :=
  fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def entry (i j : Fin n) : Form (n*n) :=
  if P.free i j then (1/2 : ℚ) • (coord (field i j) + coord (field j i))
  else Form.const (if i = j then P.diag else 0)

theorem symmetric (i j : Fin n) : P.entry j i = P.entry i j := by
  simp only [entry,P.symm i j,eq_comm (a := j) (b := i),add_comm]

def read {K : Type} [Field K] (x : Array n K) : Block n K :=
  Matrix.of fun i j => if P.free i j then (1/2 : K) * (x (field i j) + x (field j i))
    else if i = j then (P.diag:K) else 0

theorem read_embed (x : Array n ℚ) :
    P.read (embed x) = (P.read x).map (Rat.castHom ℝ) := by
  ext i j
  simp [read,embed,apply_ite Rat.cast]

theorem read_flatten {M : Block n ℝ} (pos : M.PosSemidef)
    (fixed : ∀ i j, P.free i j = false → M i j = if i = j then (P.diag:ℝ) else 0) :
    P.read (flatten M) = M := by
  ext i j
  have h : M j i = M i j := by simpa using pos.isHermitian.apply i j
  cases eq : P.free i j with
  | false => simp [read,eq,fixed i j eq]
  | true =>
    simp [read,eq,flatten,field,h]
    ring

theorem val_entry (x : Array n ℝ) (i j : Fin n) :
    val (P.entry i j) x = P.read x i j := by
  cases eq : P.free i j <;> simp [entry,eq,read,apply_ite Rat.cast,mul_add]

def cap (n : ℕ) := (n:ℚ)+1

def box (n : ℕ) (B : ℚ) : System (n*n) :=
  List.ofFn (fun i => ge (Form.const B - coord i)) ++
  List.ofFn (fun i => ge (Form.const B + coord i))

def core : System (n*n) := block P.entry P.symmetric :: box n P.bound

theorem margin (x : Array n ℝ) (r : ℝ) :
    System.Margin P.core r x ↔
      (P.read x - r • (1 : Block n ℝ)).PosSemidef ∧
      ∀ i, |x i| + r ≤ (P.bound:ℝ) := by
  simp only [core,box,System.Margin,List.mem_cons,List.mem_append,or_imp,forall_and,
    forall_eq,List.forall_mem_ofFn_iff,ge_margin,val_add,val_const,val_sub,val_coord]
  simp only [Pencil.Margin,block_value,val_entry]
  have both (a b : ℝ) : (r ≤ b-a ∧ r ≤ b+a) ↔ |a| + r ≤ b := by
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [←forall_and]
  simp only [both]
  rfl

theorem feasible (x : Array n ℝ) :
    System.Feasible P.core x ↔ (P.read x).PosSemidef ∧ InBox P.bound x := by
  have h : System.Feasible P.core x ↔ System.Margin P.core 0 x := by
    simp [System.Feasible,System.Margin,Pencil.margin_zero]
  rw [h,margin]
  simp [InBox]

theorem contains {M : Block n ℝ} (pos : M.PosSemidef) (tr : M.trace ≤ (P.bound:ℝ))
    (fixed : ∀ i j, P.free i j = false → M i j = if i = j then (P.diag:ℝ) else 0) :
    System.Feasible P.core (flatten M) := by
  rw [feasible,read_flatten P pos fixed]
  exact ⟨pos,fun _ => (entry_bound pos _ _).trans tr⟩

theorem cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity

theorem outer : OuterBound (System.Feasible P.core) ((cap n:ℝ)*P.bound) := by
  intro x hx
  obtain ⟨_,small⟩ := (P.feasible x).mp hx
  calc
    _ ≤ ∑ _ : Fin (n*n), (P.bound:ℝ)^2 := Finset.sum_le_sum fun i _ => by
      rw [←sq,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (small i) 2
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      unfold cap
      push_cast
      nlinarith

def score (C : Block n ℚ) := ∑ i, ∑ j, C i j • P.entry i j

theorem val_score (C : Block n ℚ) (x : Array n ℝ) :
    val (P.score C) x = ∑ i, ∑ j, (C i j:ℝ) * P.read x i j := by
  simp [score,val_entry]

end Pattern
end MatrixAlgorithms.SDP

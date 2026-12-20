import GraphAlgorithms.Banked.ElectricalRAM
import MatrixAlgorithms.Banked.Dense

/-! Materialize I + L from the stored graph. Four scatter passes add the
two diagonal and two off-diagonal entries per edge. This costs O(n² + m),
also for parallel edges and self-loops. -/
namespace RealRAM.Electrical.Assembly
open RealRAM.Dense Matrix Finset
open GraphAlgorithms.Electrical
noncomputable section
variable {n m : ℕ} (G : Graph n m) {s : Memory}

def row : NatExpr 1 true := NatExpr.quot idx (header 0)
def col : NatExpr 1 true := NatExpr.rem idx (header 0)
def delta := ScalarExpr.cast (.sub (.lit 1) (.add (.sub row col) (.sub col row)))
def identity := tabulate (.mul (header 0) (header 0)) 1 delta

theorem identity_spec (h : G.Stored s) :
    Hoare identity (· = s) (fun t => ScalarFrame 1 s t ∧ Holds 1 (flat (1 : Mat n n)) t)
      (6 + n*n*26) := by
  refine tabulate_spec emptyEnv s (.mul (header 0) (header 0)) 1 delta _
    (congrArg₂ (· * ·) h.vertices h.vertices) ?_
  intro k t f _
  change ((1 - (k.val / t.nat 0 0 - k.val % t.nat 0 0 +
      (k.val % t.nat 0 0 - k.val / t.nat 0 0)) : ℕ) : ℝ) = _
  rw [f.nat, h.vertices, flat, Matrix.one_apply]
  split
  next he =>
    have eq : k.val / n = k.val % n := congrArg Fin.val he
    simp [eq]
  next he =>
    have ne : k.val / n ≠ k.val % n := fun eq => he (Fin.ext eq)
    rw [show 1 - (k.val / n - k.val % n + (k.val % n - k.val / n)) = 0 by omega]
    simp

def endpoint (a : Bool) := if a then G.src else G.dst
def address (a : Bool) := if a then Graph.leftAddr else Graph.rightAddr

theorem read_endpoint (h : G.Stored s) (a : Bool) (i : Fin m) :
    (address a).read (RealRAM.push i.val emptyEnv) s = (endpoint G a i).val := by
  cases a
  · exact h.dst i
  · exact h.src i

def dest (a b : Bool) := offset (header 0) (address a) (address b)
def value (a b : Bool) : ScalarExpr 1 true := if a = b then .load 0 idx else Graph.negative (.load 0 idx)
def pass (a b : Bool) := scatter (header 1) 1 (dest a b) (value a b)

def contribution (a b : Bool) : Vec (n*n) := fun k => ∑ i,
  if k = finProdFinEquiv (endpoint G a i, endpoint G b i)
  then (if a = b then G.weight i else -G.weight i) else 0

theorem pass_spec (h : G.Stored s) (a b : Bool) {v : Vec (n*n)} (hv : Holds 1 v s) :
    Hoare (pass a b) (· = s)
      (fun t => ScalarFrame 1 s t ∧ Holds 1 (v + contribution G a b) t)
      (scatterCost (header 1) m (dest a b) (value a b)) := by
  refine scatter_spec emptyEnv s (header 1) 1 (dest a b) (value a b)
    (fun i => finProdFinEquiv (endpoint G a i, endpoint G b i))
    (fun i => if a = b then G.weight i else -G.weight i) v h.edges hv ?_
  intro i t f
  have ht := h.keep f (by decide)
  constructor
  · change (address b).read (RealRAM.push i.val emptyEnv) t + t.nat 0 0 * (address a).read (RealRAM.push i.val emptyEnv) t = _
    rw [ht.vertices, read_endpoint G ht b i, read_endpoint G ht a i]
    rfl
  · by_cases e : a = b <;> simp [value, e, Graph.negative, ScalarExpr.read, idx, RealRAM.push, NatExpr.read, ht.weight i]

theorem formula :
    flat (1 + G.lap) = flat (1 : Mat n n) + contribution G true true +
      contribution G false false + contribution G true false + contribution G false true := by
  funext k
  let p : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  obtain ⟨⟨i,j⟩,rfl⟩ := p.surjective k
  have eq (A : Mat n n) : flat A (p (i,j)) = A i j := by
    change A (p.symm (p (i,j))).1 (p.symm (p (i,j))).2 = _
    rw [p.symm_apply_apply]
  simp only [Pi.add_apply, eq, Matrix.add_apply]
  rw [Graph.lap, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, diagonal_mul, Graph.incidence, Matrix.of_apply, contribution,
    p, Equiv.apply_eq_iff_eq, Prod.mk.injEq, endpoint, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro e _
  simp only [ite_and]
  split_ifs <;> ring

def build := identity ;; pass true true ;; pass false false ;; pass true false ;; pass false true
def cost (n m : ℕ) := (6 + n*n*26) + ((3 + m*23) + ((3 + m*23) + ((3 + m*25) + (3 + m*25))))

theorem build_spec (h : G.Stored s) :
    Hoare build (· = s) (fun t => ScalarFrame 1 s t ∧ Holds 1 (flat (1 + G.lap)) t)
      (cost n m) := by
  rw [formula]
  apply (identity_spec G h).bind
  rintro t ⟨f, x⟩
  apply (pass_spec G (h.keep f (by decide)) true true x).bind
  rintro u ⟨g, y⟩
  have gu := f.trans g
  apply (pass_spec G (h.keep gu (by decide)) false false y).bind
  rintro v ⟨k, z⟩
  have gv := gu.trans k
  apply (pass_spec G (h.keep gv (by decide)) true false z).bind
  rintro w ⟨q, hw⟩
  have gw := gv.trans q
  apply (pass_spec G (h.keep gw (by decide)) false true hw).post
  exact fun _ ht => ⟨gw.trans ht.1, ht.2⟩

end
end RealRAM.Electrical.Assembly

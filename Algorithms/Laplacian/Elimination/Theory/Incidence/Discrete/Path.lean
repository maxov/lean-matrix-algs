import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Batch

/-! A linear stream. The first N words serve the pivot pool in reverse
order. The rest are consecutive weighted/uniform pairs. Each step uses
the draw count in the mathematical state as its cursor. -/
namespace GraphAlgorithms.Elim.Incidence.Discrete
open RAMLib.Random
noncomputable section
variable {N q R : ℕ}

def offset (a : Store N) := N + 2*a.draws

def choices (a : Store N) (k : Fin N) (z : Fin (degree a.edges k) → Pair R) :
    Tape (degree a.edges k) := (batchInput _ (weights_pos a.edges k) z).pairs

def row (x : ℕ → Fin R) (a : Store N) (k : Fin N) :=
  choices a k (block (offset a) x)

abbrev Result (N : ℕ) := Store N × ℕ

def charge (a : Store N) (k : Fin N) (t : Tape (degree a.edges k)) (y : Result N) : Result N :=
  (y.1, Quantile.scanCost (weights a.edges k) t + y.2)

def path (x : ℕ → Fin R) : {q : ℕ} → (Fin q → Fin N) → Store N → Result N
  | 0, _, a => (a,0)
  | q+1, v, a =>
    let i := pivot q (x q)
    let k := v i
    let t := row x a k
    charge a k t (path x (v ∘ Pool.remove i) (a.step k t))

variable {x y : ℕ → Fin R} {a : Store N} {v : Fin q → Fin N}

theorem draws (x : ℕ → Fin R) (v : Fin q → Fin N) (a : Store N) :
    a.draws ≤ (path x v a).1.draws := by
  induction q generalizing a with
  | zero => rw [path]
  | succ q ih =>
    rw [path]
    exact (Nat.le_add_right _ _).trans (ih _ (a.step _ _))

theorem row_eq (k : Fin N)
    (h : ∀ i, offset a ≤ i → i < offset a + 2*degree a.edges k → x i = y i) :
    row x a k = row y a k := by
  apply congrArg (choices a k)
  funext i
  exact Prod.ext (h _ (by omega) (by omega))
    (h _ (by omega) (by omega))

theorem same (hp : ∀ i, i < q → x i = y i)
    (he : ∀ i, offset a ≤ i → i < offset (path x v a).1 → x i = y i) :
    path x v a = path y v a := by
  induction q generalizing a with
  | zero => simp [path]
  | succ q ih =>
    let i := pivot q (x q)
    let k := v i
    let t := row x a k
    let b := a.step k t
    have e : (path x v a).1 = (path x (v ∘ Pool.remove i) b).1 := by rw [path]; rfl
    have step : offset b = offset a + 2*degree a.edges k := by
      unfold offset b Store.step; dsimp; omega
    have le : offset b ≤ offset (path x v a).1 := by
      rw [e]
      have := draws x (v ∘ Pool.remove i) b
      unfold offset; omega
    have ht := row_eq (x := x) (y := y) (a := a) k (fun j l h => he j l (by omega))
    have eq := ih (v := v ∘ Pool.remove i) (a := b) (fun j hj => hp j (by omega))
      (fun j l h => he j (by omega) (by rwa [e]))
    rw [path,path,← hp q (by omega)]
    change charge a k t (path x (v ∘ Pool.remove i) b) =
      charge a k (row y a k) (path y (v ∘ Pool.remove i) (a.step k (row y a k)))
    rw [← ht,eq]

theorem future (hp : ∀ i, i < q → x i = y i)
    (he : ∀ i, offset a ≤ i → x i = y i) : path x v a = path y v a :=
  same hp (fun i hi _ => he i hi)

def expense (N M R : ℕ) : ℝ := ((N:ℝ)+2*M*M)*(2/(R:ℝ))

end
end GraphAlgorithms.Elim.Incidence.Discrete

import Algorithms.Laplacian.Schur.Theory.Halving
import Algorithms.Graph.Basic.Theory.Rational

/-!
# Preparing a halving chain from a coordinate graph

Separate the cost of preparing a reusable solver from each later query.
The meter charges traversals at the level of array cells, edit records
and scalar recurrence steps. It reserves a complete scan for each
membership test, including early successes. These are abstract prices.
They give neither RAM instruction counts nor rational bit complexity.
-/
namespace GraphAlgorithms.Schur.Halving.Preparation
open Matrix MatrixAlgorithms MatrixAlgorithms.RationalVector
open MatrixAlgorithms.Chebyshev (energy)
open GraphAlgorithms.Schur.Rational
variable {n m : ℕ}

/-- The prefix builds the initial table, then for each pivot materializes
n² entries, enumerates n candidate indices, tests n edits, and traverses at
most n edits for each of reverse and append. It reverses the final edit
list, prepares the transposed list (reverse and map), and tabulates the
reciprocal diagonal. -/
def prefixPrice (n pivots edits : ℕ) :=
  n^2 + pivots*(n^2+4*n+1) + 3*edits + n

/-- Construct the order (enumerate and filter), test all pairs, and sum
the omitted conductances in each row. A pair is tested once to set the
entry and again for the diagonal correction. Then extract the reduced
matrix and build both lookup tables. The inner count includes its final
successful comparison. -/
def levelPrice (n k pivots edits count : ℕ) :=
  2*n + 3*n^2 + prefixPrice n pivots edits + k^2 + k + n*(pivots+1) + (count+1) + 1

/-- Charge each level once, independently of how many times it is queried. -/
def metered {n : ℕ} (A : Mat n ℚ) : Ready n × ℕ :=
  if h : n < 2 then
    let p := terminal A (List.finRange n)
    (.direct p,n + prefixPrice n n p.front.length + 1)
  else
    let l := order n
    let s := level (Spokes.trim A ⟨0,by omega⟩) l (keep n)
    let t := inner (n/2)
    let j := t.count
    let rest := metered s.matrix
    (.nested s t.m t.M j rest.1,
      levelPrice n (n/2) l.length s.passes.front.length j + rest.2)
termination_by n
decreasing_by omega

theorem result (A : Mat n ℚ) : (metered A).1 = (plan n).prepare A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [metered,plan]
    split
    · rfl
    simp only [Plan.prepare,ih (n/2) (by omega)]

private theorem size (A : Mat n ℚ) {l : List (Fin n)} (len : l.length ≤ n) :
    (build (real A) l).ops.length ≤ n^2 := by
  rw [sq]
  exact (length_bound ..).trans (Nat.mul_le_mul_right n len)

private theorem prefix_bound {a b : ℕ} (length : a ≤ n) (edits : b ≤ n^2) :
    prefixPrice n a b ≤ n^3 + 8*n^2 + 2*n := by
  calc
    _ ≤ prefixPrice n n (n^2) := by unfold prefixPrice; gcongr
    _ = _ := by unfold prefixPrice; ring

private theorem local_bound {k a b j : ℕ} (pos : 0 < n) (less : k ≤ n)
    (length : a ≤ n) (edits : b ≤ n^2) (calls : j ≤ 2) :
    levelPrice n k a b j ≤ 24*n^3 := by
  have h := prefix_bound length edits
  have kk := Nat.pow_le_pow_left less 2
  have lk : n*(a+1) ≤ n^2+n := by
    rw [sq,← Nat.mul_succ]
    exact Nat.mul_le_mul_left n (by omega)
  have n2 : n ≤ n^2 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 2)
  have n3 := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
  unfold levelPrice
  omega

theorem price (A : Mat n ℚ) : (metered A).2 ≤ 32*n^3+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [metered]
    split
    · next base =>
      simp only [terminal_size]
      have h := prefix_bound (le_refl n) (size A (l := List.finRange n) (by simp))
      interval_cases n <;> norm_num at * <;> omega
    next more =>
      let r : Fin n := ⟨0,by omega⟩
      let B := Spokes.trim A r
      let S := level B (order n) (keep n)
      have len : (order n).length ≤ n := by
        simpa [order] using
          List.length_filter_le (fun i : Fin n => decide (n/2 ≤ i.val)) (List.finRange n)
      have it : (inner (n/2)).count ≤ 2 := by
        rw [Chebyshev.Rational.Target.count_eq]
        change (inner (n/2)).index ≤ 2
        rw [count]
        split <;> decide
      have localCost := local_bound (by omega : 0 < n) (Nat.div_le_self n 2) len (size B len) it
      have tail := ih (n/2) (by omega) S.matrix
      have le := Nat.pow_le_pow_left (show 2*(n/2) ≤ n by omega) 3
      rw [mul_pow] at le
      change levelPrice n (n/2) (order n).length S.passes.front.length
        (inner (n/2)).count + (metered S.matrix).2 ≤ _
      rw [show S.passes.front.length = (build (real B) (order n)).ops.length from level_size ..]
      omega


structure Prepared (n : ℕ) where
  root : Table n
  chain : Ready n

/-- Coalesce, copy to the root table and prepare the entire recursion.
In addition to the signed scatter and initialization writes, reserve one
index and three coordinate reads for every original edge. -/
def prepare (G : RationalGraph n m) : Prepared n × ℕ :=
  let a := G.assemble
  let root := store (RationalGraph.matrix a.1)
  let chain := metered root.matrix
  (⟨root,chain.1⟩,a.2+4*m+n^2+chain.2)

theorem prepare_price (G : RationalGraph n m) :
    (prepare G).2 ≤ 8*m + 2*n^2 + 32*n^3 + 1 := by
  simp only [prepare,G.assemble_spec.2,store_eq]
  have := price (RationalGraph.matrix G.assemble.1)
  omega

/-- Subsequent solves reuse the compressed matrices and edit lists. -/
def Prepared.solve (c : Prepared n) (ε : ℚ) (pos : 0 < ε) (b x : Vector ℚ n) :=
  (goal n ε pos).iterate (product c.root.matrix) c.chain.query b x

theorem prepared_solve (G : RationalGraph n m) (ε : ℚ) (pos : 0 < ε) (b x : Vector ℚ n) :
    (prepare G).1.solve ε pos b x =
      Halving.solve (RationalGraph.matrix G.assemble.1) ε pos b x := by
  simp only [Prepared.solve,prepare,store_eq,result,Halving.solve,Plan.solve]

/-- The graph may have zero edges, isolated vertices, loops, parallel
edges, multiple positive components or no vertices at all. -/
theorem graph_approximate (G : RationalGraph n m) (ε : ℚ) (pos : 0 < ε)
    (b x : Vector ℚ n) {z : Vec n} (sol : G.graph.lap *ᵥ z = embed b) :
    G.graph.seminorm (embed ((prepare G).1.solve ε pos b x) - z) ≤
      ε * G.graph.seminorm (embed x-z) := by
  let A := RationalGraph.matrix G.assemble.1
  have eq : real A = G.graph.lap := G.assemble_spec.1
  have run := approximate A (eq.symm ▸ lap_network G.graph) ε pos b x
    (z := z) (by rwa [eq])
  rw [eq] at run
  rw [prepared_solve,Graph.seminorm,Graph.seminorm,Graph.energy,Graph.energy,
    dotProduct_comm,dotProduct_comm (embed x-z)]
  exact run


theorem count_bound (n : ℕ) (ε : ℚ) (pos : 0 < ε) :
    (goal n ε pos).count ≤ ⌈Real.log (2 / (ε:ℝ))⌉₊ := by
  by_cases small : (1:ℝ) ≤ ε
  · let t := goal n ε pos
    exact t.count_eq.le.trans ((Chebyshev.stopIndex_zero t.positive t.ordered
      t.tolerance small).le.trans (Nat.zero_le _))
  apply (goal n ε pos).count_le.trans
  have hp : (0:ℝ) < ε := by exact_mod_cast pos
  have hl := Real.log_nonneg (show 1 ≤ 2 / (ε:ℝ) by rw [le_div_iff₀ hp]; linarith)
  unfold Chebyshev.steps
  apply Nat.ceil_mono
  by_cases base : n < 2
  · norm_num [goal,lower,upper,base]
    linarith
  have four : Real.sqrt 4 = 2 := by
    convert Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num) using 2
    norm_num
  norm_num [goal,lower,upper,base]
  rw [four]
  linarith

/-- A separate budget for each subsequent solve, counting dense matrix
accesses and elementary edits as in `Halving.query_cost`. -/
theorem graph_query_cost (G : RationalGraph n m) (ε : ℚ) (pos : 0 < ε)
    (b x : Vector ℚ n) :
    let c := (prepare G).1
    let t := goal n ε pos
    let ans := Chain.iterate Halving.price 1 ((plan n).view c.root.matrix)
      G.graph.lap (embed b) (embed x) t.m t.M t.count
    ans.1 = embed (c.solve ε pos b x) ∧
      ans.2 ≤ 6*n^2*⌈Real.log (2 / (ε:ℝ))⌉₊ := by
  have run := query_cost (RationalGraph.matrix G.assemble.1) ε pos b x
  have eq : real (RationalGraph.matrix G.assemble.1) = G.graph.lap := G.assemble_spec.1
  rw [eq] at run
  dsimp only
  rw [prepared_solve]
  simp only [prepare,store_eq]
  exact ⟨run.1,run.2.1.trans (Nat.mul_le_mul_left _ (count_bound ..))⟩

end GraphAlgorithms.Schur.Halving.Preparation

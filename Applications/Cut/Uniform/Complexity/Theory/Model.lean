/-
Finite work accounting for the pricing game. The model charges real-RAM
operations in bounded blocks, sorting comparisons, event visits and calls
to the two external primitives. The deterministic upper bound applies even
to a run that exhausts its call allowance. This file does not assign a cost
to Lean's representation of a function or to evaluating proof witnesses.
-/
import Applications.Cut.Uniform.Complexity.Theory.ScheduleCost
import Applications.Cut.Uniform.SparseTests.Theory.Layout

noncomputable section
namespace UniformCut.Work
open RealCut Sides SparseTests
variable {V E I L : Type}

def depth (n : ℕ) := 2 * bits n + 2
def probeDepth (n d c : ℕ) := 7 + (3*d+c+4) + bits n

/-- Enough merge levels for the sentinel, vertices and endpoint events. -/
theorem sweep_room {n m : ℕ} (density : m ≤ n^2) : n + 2*m + 1 ≤ 2^(depth n) := by
  have a := width n
  have h := Nat.pow_le_pow_left a.le 2
  have s : (2:ℕ) ^ bits n ≤ (2^bits n)^2 := by
    simpa using (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^bits n) (by decide : 1 ≤ 2))
  rw [depth, pow_add, Nat.mul_comm 2 (bits n), pow_mul]
  omega

/-- Enough merge levels for the edgewise median over 72r probes. -/
theorem probe_room (n d c : ℕ) : 72 * precision n d c ≤ 2^(probeDepth n d c) := by
  have a := Nat.lt_two_pow_self (n := 3*d+c+4)
  have b := Nat.lt_two_pow_self (n := bits n)
  rw [probeDepth, pow_add, pow_add, precision, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) a.le) b.le

/-- All three solve counts per call. The last group is an upper bound
    because a successful sweep needs no sketch samples. -/
def perCallSolves (vs : List V) (d c : ℕ) :=
  iters vs + 6 * precision vs.length d c + 72 * precision vs.length d c

def solves (vs : List V) (es : List E) (is : List I) (K : ℝ) (d c : ℕ) :=
  Observed.limit es is K * perCallSolves vs d c

/-- One median of the vertex values and a merge and scan of each sign. -/
def sweepCost (n m : ℕ) :=
  n * (depth n + 1) + 2 * (n + 2*m + 1) * (depth n + 1)

/-- One sort per edge, including a linear pass to select the middle. -/
def medianCost (n m d c : ℕ) :=
  m * (72 * precision n d c) * (probeDepth n d c + 1)

/-- Work for graph setup, partition tables, generating the incidence stream,
    accumulating denominators, initializing tests and final comparisons.
    The factor 8 allows a constant number of scalar blocks per item. -/
def initialCost (n m levels testsCount nnz setup : ℕ) :=
  setup + 8 * ((n+m) * (levels+1) + testsCount + nnz)

/-- A solve costs sdd plus 16 blocks per input item for forming the system,
    generating probes, recentering, checking energy and collecting outputs.
    A further 16 blocks per graph, test and incidence item cover the fixed
    passes, including both sparse scatter operations and the weight update.
    These constants specify the accounting convention for local arithmetic. -/
def callCost (n m testsCount nnz s d c sdd : ℕ) :=
  s * (sdd + 16 * (n+m)) + 16 * ((n+m) + testsCount + nnz) +
  sweepCost n m + medianCost n m d c

variable [DecidableEq I]

/-- The exact test list and incidence stream enter the work budget. -/
def totalCost (vs : List V) (es : List E) (src dst : E → V) (is : List I)
    (ls : List L) (owner : L → V → Option I) (K : ℝ) (d c setup sdd : ℕ) :=
  let n := vs.length
  let m := es.length
  let N := (tests es is).length
  let X := (entries es src dst ls owner).length
  initialCost n m ls.length N X setup +
    Observed.limit es is K * callCost n m N X (perCallSolves vs d c) d c sdd

/-- A single indexed pass is bounded by the number of emitted incidences.
    In particular, this bound applies to either destination of the scatter. -/
theorem passCost {A : Type} [DecidableEq A] (es : List E) (src dst : E → V)
    (ls : List L) (owner : L → V → Option I)
    (key : (E ⊕ I) × E → A) (amount : (E ⊕ I) × E → ℝ) :
    (scatter (entries es src dst ls owner) key amount).2 ≤ es.length * (1 + 2*ls.length) := by
  rw [scatter_cost]
  exact entries_bound es src dst ls owner

private theorem call_bound {n m N X P s d c sdd : ℕ}
    (hn : 2 ≤ n) (b : bits n ≤ P) (size : N ≤ m + n*P) (inc : X ≤ m * (1 + 2*P))
    (count : s ≤ 79 * ((3*d+c+4) * P)) (external : sdd ≤ (n+m) * P) :
    callCost n m N X s d c sdd ≤ 1746 * (n+m) * ((3*d+c+4)*P)^2 := by
  let U := (3*d+c+4)*P
  have pp : 1 ≤ P := (bits_pos n).trans_le b
  have RU : 3*d+c+4 ≤ U := Nat.le_mul_of_pos_right _ pp
  have PU : P ≤ U := Nat.le_mul_of_pos_left _ (by omega : 0 < 3*d+c+4)
  have bb := b.trans PU
  have mu : n+m ≤ (n+m)*U := Nat.le_mul_of_pos_right _ (by omega)
  have N' : N ≤ (n+m)*U := by
    rw [Nat.add_mul]
    have h := Nat.mul_le_mul_left n PU
    have k : m ≤ m*U := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have X' : X ≤ 3*((n+m)*U) := by
    calc
      _ ≤ (n+m)*(3*U) := inc.trans (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have m2 : (n+m)*U ≤ (n+m)*U^2 := by
    rw [pow_two, ← mul_assoc (n+m) U U]
    exact Nat.le_mul_of_pos_right _ (show 0 < U from pp.trans PU)
  have sdd' := external.trans (Nat.mul_le_mul_left (n+m) PU)
  have solver : s * (sdd + 16 * (n+m)) ≤ 1343 * (n+m) * U^2 := by
    calc
      _ ≤ 79*U * (17*((n+m)*U)) := Nat.mul_le_mul count (by omega)
      _ = _ := by ring
  have fixed : 16 * ((n+m) + N + X) ≤ 80 * (n+m) * U^2 := by
    rw [mul_assoc]
    omega
  have sweep : sweepCost n m ≤ 35 * (n+m) * U^2 := by
    have h : depth n + 1 ≤ 5*U := by unfold depth; omega
    unfold sweepCost
    rw [← add_mul]
    calc
      _ ≤ 7*(n+m) * (5*U) := Nat.mul_le_mul (by omega) h
      _ = 35 * ((n+m)*U) := by ring
      _ ≤ _ := by rw [mul_assoc]; omega
  have med : medianCost n m d c ≤ 288 * (n+m) * U^2 := by
    have h : probeDepth n d c + 1 ≤ 4*U := by unfold probeDepth; omega
    have hq := Nat.mul_le_mul_left (3*d+c+4) b
    calc
      _ ≤ (n+m) * (72 * U) * (4*U) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 72 hq)) h
      _ = _ := by ring
  unfold callCost
  change _ ≤ 1746 * (n+m) * U^2
  rw [mul_assoc 1343] at solver
  rw [mul_assoc 80] at fixed
  rw [mul_assoc 35] at sweep
  rw [mul_assoc 288] at med
  rw [mul_assoc 1746]
  omega

private theorem initial_bound {n m levels N X P setup : ℕ}
    (pp : 1 ≤ P) (lev : levels ≤ P) (size : N ≤ m + n*P)
    (inc : X ≤ m * (1 + 2*P)) (external : setup ≤ (n+m) * P) :
    initialCost n m levels N X setup ≤ 49 * ((n+m)*P) := by
  have s : (n+m)*(levels+1) ≤ 2*((n+m)*P) := by
    calc
      _ ≤ (n+m)*(2*P) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have t : N ≤ (n+m)*P := by
    rw [add_mul]
    have h : m ≤ m*P := Nat.le_mul_of_pos_right _ pp
    omega
  have x : X ≤ 3*((n+m)*P) := by
    calc
      _ ≤ (n+m)*(3*P) := inc.trans (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  unfold initialCost
  omega

variable {vs : List V} {es : List E} {src dst : E → V} {is : List I}
  {ls : List L} {owner : L → V → Option I} {test : I → Side ℝ vs} {K : ℝ}

omit [DecidableEq I] in
theorem layout_limit (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    {d : ℕ} (hd : 1 ≤ d) (density : es.length ≤ vs.length^2) (ne : is ≠ [])
    (hk : 1 ≤ K) (top : K ≤ ((bits vs.length ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits vs.length ^ d) :
    Observed.limit es is K ≤ 5 * (bits vs.length ^ d)^3 := by
  have b : bits vs.length ≤ bits vs.length ^ d := by
    simpa using Nat.pow_le_pow_right (bits_pos vs.length) hd
  exact limit_bound es is hk top ne ((tests_bound g lay).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ levels) _)) density b

/-- A common accounting lemma for polynomial and polylogarithmic schedules. -/
theorem budget_for (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (d c P : ℕ) (hn : 2 ≤ vs.length) (b : bits vs.length ≤ P)
    (lim : Observed.limit es is K ≤ 5 * P^3)
    (levels : ls.length ≤ P) (setup sdd : ℕ)
    (setup_le : setup ≤ (vs.length + es.length) * P)
    (sdd_le : sdd ≤ (vs.length + es.length) * P) :
    solves vs es is K d c ≤ 400 * (3*d+c+4) * P^4 ∧
    totalCost vs es src dst is ls owner K d c setup sdd ≤
      10000 * (3*d+c+4)^2 * (vs.length + es.length) * P^5 := by
  let n := vs.length
  let m := es.length
  let R := 3*d+c+4
  let M := n + m
  let N := (tests es is).length
  let X := (entries es src dst ls owner).length
  have pp : 1 ≤ P := (bits_pos n).trans_le b
  have s : perCallSolves vs d c ≤ 79 * (R*P) := by
    have a : iters vs ≤ precision n d c := (rate_calls vs).trans (precision_ge n d c)
    have r : precision n d c ≤ R*P := Nat.mul_le_mul_left R b
    change iters vs + 6*precision n d c + 72*precision n d c ≤ _
    omega
  constructor
  · calc
      _ ≤ 5 * P^3 * (79 * (R*P)) := Nat.mul_le_mul lim s
      _ = 395 * R * P^4 := by ring
      _ ≤ 400 * R * P^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · have size : N ≤ m + n*P := (tests_bound g lay).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left n levels) m)
    have inc : X ≤ m * (1 + 2*P) := (entries_bound es src dst ls owner).trans
      (Nat.mul_le_mul_left m (Nat.add_le_add_left (Nat.mul_le_mul_left 2 levels) 1))
    have init := initial_bound pp levels size inc setup_le
    have step := call_bound hn b size inc s sdd_le
    have high : M * P ≤ M * (R^2 * P^5) := by
      have grow : P ≤ P^5 := by
        simpa using Nat.pow_le_pow_right pp (by decide : 1 ≤ 5)
      have r : 0 < R := by unfold R; omega
      exact Nat.mul_le_mul_left M (grow.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    calc
      _ ≤ 49 * (M * (R^2 * P^5)) + (5 * P^3) * (1746 * M * (R*P)^2) :=
        Nat.add_le_add (init.trans (Nat.mul_le_mul_left 49 high)) (Nat.mul_le_mul lim step)
      _ = 8779 * R^2 * M * P^5 := by ring
      _ ≤ 10000 * R^2 * M * P^5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- Explicit polylogarithmic dependence on the bit length of n.
    setup covers graph preprocessing and test construction. sdd bounds
    each linear system solve at the required accuracy. -/
theorem budget (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (d c : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ vs.length)
    (density : es.length ≤ vs.length^2) (ne : is ≠ [])
    (hk : 1 ≤ K) (top : K ≤ ((bits vs.length ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits vs.length ^ d) (setup sdd : ℕ)
    (setup_le : setup ≤ (vs.length + es.length) * bits vs.length ^ d)
    (sdd_le : sdd ≤ (vs.length + es.length) * bits vs.length ^ d) :
    solves vs es is K d c ≤ 400 * (3*d+c+4) * (bits vs.length ^ d)^4 ∧
    totalCost vs es src dst is ls owner K d c setup sdd ≤
      10000 * (3*d+c+4)^2 * (vs.length + es.length) * (bits vs.length ^ d)^5 := by
  exact budget_for g lay d c (bits vs.length ^ d) hn
    (by simpa using Nat.pow_le_pow_right (bits_pos vs.length) hd)
    (layout_limit g lay hd density ne hk top levels) levels setup sdd setup_le sdd_le

end UniformCut.Work

import Algorithms.Graph.MaxFlow.Accelerated.Dimensions

/-! Dimension-only work bound. Bisection uses a number of saddle steps
linear in the inverse tolerance, with a logarithmic precision overhead.
The last demand repair uses constant accuracy. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms MatrixAlgorithms.Workspace LevelOrder Balance
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {b w m Y : ℕ}
local notation "N" => Fintype.card V
local notation "R" => Fintype.card E
local notation "D" => Fintype.card (Signed ps)
local notation "Z" => Fintype.card (BoxSimplex.Slot E ps)

def bits (b : ℕ) := 2*b+12

omit [DecidableEq V] in
theorem room (g : G.Input b) : 16*dim N R b < 2^bits b := by
  obtain ⟨v,e⟩ := g.card_bound
  have k : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have le := Nat.mul_le_mul k (Nat.add_le_add v e)
  rw [Nat.mul_add (2^b),← pow_add] at le
  rw [bits,two_mul,pow_add _ _ 12]
  have := Nat.two_pow_pos (b+b)
  unfold dim page
  omega

private theorem query_bound (dim : G.Dimensions (tests ps) m)
    (fit : 16*m < 2^w) (scale : ps.length*R ≤ m) (a j : ℕ) :
    Search.cost G ps (Compact.timeBound R D Z a j) + 1 + 2 ≤
      (5000+19*w+j*(3000+48*a))*m := by
  have depth := (dim.depth fit).1
  rw [Order.orderDepth,Nat.log2_eq_log_two] at depth
  have log := Nat.mul_le_mul dim.vertices (show Nat.log 2 N ≤ w by omega)
  rw [Nat.mul_comm m] at log
  have signed : D ≤ 2*m := by
    simp only [Signed,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have := dim.rows
    rw [Fintype.card_prod,Fintype.card_fin] at this
    omega
  have card : Fintype.card ((Fin ps.length × V) × Bool) ≤ 2*m := signed
  have records : Z ≤ 4*m := by
    rw [BoxSimplex.records,Nat.mul_assoc]
    omega
  obtain ⟨n,e,r,h,p⟩ := dim
  have step : RAMLib.BoxSimplex.Pages.passCost R D Z a + 1 + 2 ≤ (3000+48*a)*m := by
    have mul := Nat.mul_le_mul_right a signed
    rw [Nat.mul_assoc 2,Nat.mul_comm m] at mul
    rw [RAMLib.BoxSimplex.Pages.passCost,Nat.mul_assoc 24,Nat.add_mul,Nat.mul_assoc 48]
    omega
  have loops := Nat.mul_le_mul_left j step
  rw [← Nat.mul_assoc j] at loops
  rw [Search.cost,Compact.gameBill,Compact.timeBound,Compact.setupTime,COO.height,
    COO.weights,COO.columns,RAMLib.BoxSimplex.Pages.time,RAMLib.BoxSimplex.Pages.initCost,
    Compact.biasTime,Compact.readTime,Decision.time,Decision.assessTime,Decision.rejectTime,
    sweepTime,Tournament.cutTime,Tournament.sort_bound,responseTime,discrepancyTime,
    rows,Nat.add_mul (5000+19*w),Nat.add_mul 5000,Nat.mul_assoc 19]
  omega

def rate (w T L Y d : ℕ) :=
  let j := iterations T Y d
  let a := RAMLib.BoxSimplex.squarings L j
  buildRate L + (3600 + L*(gameRate w T+64)) +
    calls L Y * (5000+19*w+j*(3000+48*a))

theorem bill_bound (h : G.Dimensions (tests ps) m) (fit : 16*m < 2^w)
    (scale : ps.length*R ≤ m) :
    Search.bill G ps b (Search.time G ps (width b) b Y) ≤
      rate w (width b) b Y D * m := by
  have loop := Nat.mul_le_mul_left (calls b Y) (query_bound h fit scale
    (RAMLib.BoxSimplex.squarings b (iterations (width b) Y D)) (iterations (width b) Y D))
  rw [← Nat.mul_assoc (calls b Y)] at loop
  have aux := h.repairCost (width b) fit b
  have build := h.buildCost b
  obtain ⟨n,e,r,z,p⟩ := h
  rw [Network.repairCost,Nat.add_mul 400] at aux
  simp only [Search.bill,Search.time,Search.recoveryCost,correctCost,discrepancyTime,
    startTime,seedTime,Search.prepareTime,Search.seedCost,Search.loopTime,Search.work,
    validationTime,rate,Nat.add_mul (buildRate b + _),Nat.add_mul (buildRate b),
    Nat.add_mul 3600,Nat.mul_assoc 688]
  omega

def work (n k b Y : ℕ) :=
  rate (bits b) (width b) b Y (columns n b) * dim n k b

theorem work_bound (g : G.Input b) (pos : 0 < N) (len : ps.length = b+1) :
    Search.bill G ps b (Search.time G ps (width b) b Y) ≤ work N R b Y := by
  have scale : ps.length*R ≤ dim N R b := by
    rw [len,dim,page,Nat.mul_add (b+1)]
    omega
  rw [work,← (counts (E := E) len).1]
  exact bill_bound (sizes pos len).1 (room g) scale

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated

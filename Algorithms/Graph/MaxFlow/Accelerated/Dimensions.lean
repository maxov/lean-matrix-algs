import Algorithms.Graph.MaxFlow.Search
import Algorithms.Graph.FairFlow.Theory.LevelDimensions
import Algorithms.Graph.MaxFlow.Theory.Simultaneous

/-! Compute the resident and nested page sizes from the graph dimensions.
They are independent of the tolerance and of all hierarchy outcomes. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms LevelOrder Balance
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {b : ℕ}
local notation "N" => Fintype.card V
local notation "R" => Fintype.card E

def columns (n b : ℕ) := (b+1)*n*2
def entries (k b : ℕ) := 4*(b+1)*k
def page (n k b : ℕ) := 16*((b+1)*(n+k)+1)
def dim (n k b : ℕ) := 4*page n k b
def pitch (n k b : ℕ) := stride (dim n k b)

omit [DecidableEq V] in
theorem counts (len : ps.length = b+1) :
    Fintype.card (Signed ps) = columns N b ∧
    Fintype.card (BoxSimplex.Slot E ps) = entries R b := by
  rw [BoxSimplex.records]
  simp [Signed,columns,entries,len]

theorem sizes (pos : 0 < N) (len : ps.length = b+1) :
    G.Dimensions (tests ps) (dim N R b) ∧
    Compact.Fit (pitch N R b) (page N R b) R (Fintype.card (Signed ps))
      (Fintype.card (BoxSimplex.Slot E ps)) ∧ 64 < pitch N R b := by
  have h := dimensions G ps pos (by omega)
  rw [congrArg (LevelOrder.records N R) len] at h
  obtain ⟨v,e,r,h,d⟩ := h
  unfold LevelOrder.records at v e r h d
  rw [(counts (E := E) len).1,(counts (E := E) len).2]
  have q : R ≤ (b+1)*R := Nat.le_mul_of_pos_left _ (by omega)
  have eq : entries R b = 4*((b+1)*R) := Nat.mul_assoc ..
  simp only [columns,eq,pitch,dim,stride,page,Nat.mul_add]
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,
    ⟨by omega,by omega,by omega,?_⟩,by omega⟩
  unfold COO.height COO.weights COO.columns
  omega

def unitIters (n b : ℕ) := 1024*width b*((columns n b).log2+1)

def precision (n b : ℕ) := 2*b+(unitIters n b).log2+2

theorem iters (n b Y : ℕ) :
    iterations (width b) Y (columns n b) = unitIters n b * Y := by
  unfold iterations unitIters
  ring

theorem squarings (n b : ℕ) (pos : 0 < b) (ε : ℝ) :
    RAMLib.BoxSimplex.squarings b (iterations (width b) (Setup.inverse ε) (columns n b)) =
    precision n b + (Setup.inverse ε).log2 := by
  have h : unitIters n b ≠ 0 := by unfold unitIters width; positivity
  rw [RAMLib.BoxSimplex.squarings,iters,precision,Setup.inverse]
  simp only [Nat.log2_eq_log_two,Nat.log_pow Nat.one_lt_two]
  suffices ∀ k : ℕ, Nat.log 2 (unitIters n b * 2^k) = Nat.log 2 (unitIters n b) + k by
    rw [this]
    omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Nat.mul_assoc,Nat.log_mul_base Nat.one_lt_two
      (Nat.mul_ne_zero h (Nat.two_pow_pos _).ne'),ih]
    omega

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated

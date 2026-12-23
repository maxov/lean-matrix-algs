import Applications.Cut.Uniform.Reference.Reprice
import Applications.Cut.Uniform.Reference.Branch

/-! Invariant at the head of the adaptive controller. Every legal
completion of the remaining trace must yield an accurate cut. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms SparseTests RAMLib RAMLib.Registers RAMLib.Online.Flat
open Sides Observed RealCut PricedState
variable {n m k q w p N : ℕ} {b : Board n m (Fin q) (Fin k)}
    {s : Data 25} {y : Exit 25}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

abbrev CurrentState (b : Board n m (Fin q) (Fin k)) := State n m (Fin q) (Labels b)
def turns (b : Board n m (Fin q) (Fin k)) := limit (List.finRange m) b.is b.K
def winner (b : Board n m (Fin q) (Fin k)) (a : CurrentState b) :=
  Clipping.choose (List.finRange n) (List.finRange m) b.G.src b.G.dst b.G.weight a.X b.F

variable {a : CurrentState b}

def Safe (b : Board n m (Fin q) (Fin k)) (N : ℕ) (a : CurrentState b) :=
  ∀ out, Runs b a N out →
    Success (List.finRange n) (List.finRange m) b.G.src b.G.dst b.G.weight b.F out

theorem Conditions.safe {d : ℕ} (h : b.Conditions d) (ne : b.is ≠ []) :
    Safe b b.turns (b.startState ne) := by
  intro out run
  exact safe_run_of_best (graph b.G b.edges) (by simpa using b.hn) b.conn h.positive
    b.cert b.is b.test b.K _ (firstTest_le b ne) b.layout.allI b.lower h.covered
    (fun _ => True) out run (fun _ _ => trivial)

theorem Safe.stopped (h : Safe b 0 a) : a.labels = [] := by
  by_contra ne
  obtain ⟨x,xs,eq⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨_,no,_⟩ := h none (by unfold Runs; rw [eq]; exact .timeout _ _ _ _)
  contradiction

theorem Safe.accurate (h : Safe b N a) (endGame : a.labels = []) :
    Approximation b.G (b.winner a).val.toFinset := by
  obtain ⟨X,eq,good⟩ := h (some a.X) (by unfold Runs; rw [endGame]; exact .done _ _ _)
  cases Option.some.inj eq
  exact (accurate_iff b.G _).mp good

structure Playing (p w : ℕ) (b : Board n m (Fin q) (Fin k)) (N : ℕ) (a : CurrentState b)
    (s : Data 25) : Prop where
  held : Position p w s b a
  zero : s.regs 0 = .inl 0
  idx : s.regs 8 = .inl a.labels.length
  fit : a.labels.length < 2^w
  safe : Safe b N a
  prepared : ∀ ne : a.labels ≠ [], Pending p w (s.regs 8,s) b ⟨a,ne⟩

theorem Pending.restore {σ : Active b} (h : Pending p w y b σ)
    (num : s.regs 17 = y.2.regs 17) (coord : s.regs 18 = y.2.regs 18)
    (mem : s.mem = y.2.mem) : Pending p w (s.regs 8,s) b σ := by
  refine ⟨⟨h.held.keep num coord (fun i _ => congrFun mem i),rfl,?_,?_,?_⟩,h.wide,?_⟩
  · exact fun i => (congrFun mem _).trans (h.arrays.scaled i)
  · exact fun i => (congrFun mem _).trans (h.arrays.weights i)
  · exact fun i => (congrFun mem _).trans (h.arrays.degree i)
  change Cslib.GenericRAM.OutputsSlice s.mem _ _
  rw [mem]
  exact h.input

end UniformCut.RAM.Numerical.Board

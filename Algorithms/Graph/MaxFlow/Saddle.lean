import Algorithms.Graph.MaxFlow.Theory.SparseGame
import Algorithms.Solvers.BoxSimplex.Loop

/-! A resident saddle query on a hierarchy. The two sparse pages are
independent of the threshold and can be reused across all queries. The
caller supplies the threshold-specific offset and the prescribed counts.
The charge here covers the entire query from these pages, including
initialization. It excludes constructing the tables and recovering a flow. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (ps : List (V → V)) (s t : V) (q : ℝ) (T L Y w a : ℕ)
local notation "R" => Fintype.card E
local notation "D" => Fintype.card (Signed ps)
local notation "N" => iterations T Y D
local notation "P" => RAMLib.BoxSimplex.squarings L N

structure Query (x : Machine) : Prop where
  ready : Workspace.Ready w a x
  rows : get x 34 = .inl R
  cols : get x 35 = .inl D
  precision : get x 36 = .inl P
  count : get x 37 = .inr N
  one : get x 38 = .inr 1
  zero : get x 39 = .inr 0
  operators : ∀ ab, SparsePage a x (page ab) (table G ps ab)
  linear : Stored a x (xp 0) (0 : Vec R)
  bias : Stored a x (yp 0) (COO.flatten (offset G (testsAt ps) s t q))

variable {G ps s t q T L Y w a} {x : Machine} {K ε : ℝ}

theorem Query.solve (h : Query G ps s t q T L Y w a x) :
    let p := acceleratedQuery G (testsAt ps) s t T L Y q
    let z := 4 * ps.length * R
    ∃ u, RAMLib.Clock.Checked w program x u (time R D z P N) (space R D z P a) ∧
      Result a u ⟨p.1,p.2⟩ ∧ Query G ps s t q T L Y w a u ∧ Reserved a x u 63 2 := by
  have input : RAMLib.BoxSimplex.Pages.Input (coefficient G (testsAt ps) q)
      (offset G (testsAt ps) s t q) 0 P N (Fintype.card (Slot E ps)) w a x :=
    ⟨⟨h.ready,h.rows,h.cols,h.precision,h.count,h.one,
      fun ab => ⟨_,table_entry G ps ab q,h.operators ab⟩⟩,h.zero,h.linear,h.bias⟩
  obtain ⟨u,go,data,out,fr⟩ := program_spec input
  rw [records] at go
  exact ⟨u,go,out,⟨data.ready,data.rows,data.cols,data.precision,data.count,data.one,data.zero,
    fun ab => fr.sparse (h.operators ab) (by cases ab <;> decide),data.x,data.y⟩,fr⟩

/-- One call implements the exact arithmetic query used in accelerated
bisection. Its saddle gap is certified for the whole reachable range. -/
theorem Query.accurate (h : Query G ps s t q T L Y w a x)
    (ne : s ≠ t) (ctrl : G.Controls (testsAt ps) K) (hk : 1 ≤ K)
    (ratio : G.Ratio L) (wide : 4*K ≤ T) (pos : 0 < ε) (inv : 1/ε ≤ Y)
    (lo : 0 ≤ q) (hi : q ≤ ∑ e, G.cap e) :
    let z := 4 * ps.length * R
    ∃ u p, RAMLib.Clock.Checked w program x u (time R D z P N) (space R D z P a) ∧
      Result a u p ∧ Saddle G (testsAt ps) s t q p.x p.y (ε/(12*K)) ∧
      Query G ps s t q T L Y w a u ∧ Reserved a x u 63 2 := by
  let _ := tests_nonempty ne ctrl
  obtain ⟨u,go,out,data,fr⟩ := h.solve
  exact ⟨u,_,go,out,acceleratedQuery_spec hk ratio wide pos inv (testsAt ps) s t lo hi,data,fr⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex

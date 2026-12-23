import Algorithms.Graph.MaxFlow.Theory.SignedGame
import Algorithms.Solvers.BoxSimplex.Theory.Reindex
import Algorithms.Solvers.BoxSimplex.Loop

/-! A resident saddle query on a hierarchy. The two sparse pages are
independent of the threshold and can be reused across all queries. The
caller supplies the threshold-specific offset and the prescribed counts.
The charge here covers the entire query from these pages, including
initialization. It excludes constructing the tables and recovering a flow. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset LevelOrder MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib.BoxSimplex.Pages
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
  operators : ∀ ab, SparsePage a x (page ab) (orderedTable G ps ab)
  linear : Stored a x (xp 0) (0 : Vec R)
  bias : Stored a x (yp 0) (signedVector (offset G (tests ps) s t q))

structure Output (a : ℕ) (u : Machine) (p : RAMLib.BoxSimplex.Point E (Signed ps)) : Prop where
  x : Stored a u (xp 2) (COO.flatten p.x)
  y : Stored a u (yp 2) (signedVector p.y)

variable {G ps s t q T L Y w a} {x : Machine} {K ε : ℝ}

theorem Query.solve (h : Query G ps s t q T L Y w a x) :
    let p := acceleratedQuery G (tests ps) s t T L Y q
    let z := 4 * ps.length * R
    ∃ u, RAMLib.Clock.Checked w program x u (time R D z P N) (space R D z P a) ∧
      Output ps a u ⟨p.1,p.2⟩ ∧ Query G ps s t q T L Y w a u ∧ Reserved a x u 63 2 := by
  let σ := signedPermutation (Fin ps.length × V)
  let A := coefficient G (tests ps) q
  let b := offset G (tests ps) s t q
  have input : RAMLib.BoxSimplex.Pages.Input (RAMLib.BoxSimplex.columns σ A)
      (b ∘ σ) 0 P N (Fintype.card (Slot E ps)) w a x :=
    ⟨⟨h.ready,h.rows,h.cols,h.precision,h.count,h.one,
      fun ab => ⟨_,ordered_entry G ps ab q,h.operators ab⟩⟩,h.zero,h.linear,
        by rw [signed_flatten]; exact h.bias⟩
  obtain ⟨u,go,data,out,fr⟩ := program_spec input
  rw [records] at go
  rw [RAMLib.BoxSimplex.solve_columns] at out
  have bias := data.y
  rw [signed_flatten] at bias
  have dual := out.y
  change Stored _ _ _ (COO.flatten ((RAMLib.BoxSimplex.solve A b 0
    (RAMLib.BoxSimplex.factor P) N).y ∘ σ)) at dual
  rw [signed_flatten] at dual
  exact ⟨u,go,⟨out.x,dual⟩,⟨data.ready,data.rows,data.cols,data.precision,data.count,data.one,
    data.zero,fun ab => fr.sparse (h.operators ab) (by cases ab <;> decide),data.x,bias⟩,fr⟩

/-- One call implements the exact arithmetic query used in accelerated
bisection. Its saddle gap is certified for the whole reachable range. -/
theorem Query.accurate (h : Query G ps s t q T L Y w a x)
    (ne : s ≠ t) (ctrl : G.Controls (tests ps) K) (hk : 1 ≤ K)
    (ratio : G.Ratio L) (wide : 4*K ≤ T) (pos : 0 < ε) (inv : 1/ε ≤ Y)
    (lo : 0 ≤ q) (hi : q ≤ ∑ e, G.cap e) :
    let z := 4 * ps.length * R
    ∃ u p, RAMLib.Clock.Checked w program x u (time R D z P N) (space R D z P a) ∧
      Output ps a u p ∧ Saddle G (tests ps) s t q p.x p.y (ε/(12*K)) ∧
      Query G ps s t q T L Y w a u ∧ Reserved a x u 63 2 := by
  let _ := tests_nonempty ne ctrl
  obtain ⟨u,go,out,data,fr⟩ := h.solve
  exact ⟨u,_,go,out,acceleratedQuery_spec hk ratio wide pos inv (tests ps) s t lo hi,data,fr⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex

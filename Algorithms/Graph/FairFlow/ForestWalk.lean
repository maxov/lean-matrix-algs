import Algorithms.Graph.FairFlow.Theory.RepairCost
import Algorithms.Graph.FairFlow.ForestBoot

/-! Discover a spanning forest and immediately consume the records from the final output cursor. The component count need never be known. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

namespace ForestScan
open RAMLib.Algebraic RAMLib.Sequence Indexed.Transfers
variable [DecidableEq E]
variable {u z : D}

def discover : Block := .seq LinkTable.scan Discovery.walk

theorem discover_spec (fit : Room G w a) (h : Raw G a u.mem) (hdr : Header G a u) :
    ∃ z : D, ∃ p, ExecWithin w discover u z (walkTime G) ∧
      Discovery.Output z p (tree G) ∧ p+(tree G).length = base a 9 ∧ base a 7 ≤ p ∧
      Frame (M := real) ((insert 19 LinkTable.work) ∪ Discovery.scratch)
        (Set.Ico (base a 7) (base a 14)) u z := by
  obtain ⟨v,scan,ready,e⟩ := boot_spec fit h hdr
  have := h.vertices
  have := h.edges
  have out : (layout G a).low+4*G.searchSteps ≤ base a 9 := by
    change 64+7*a+4*(Fintype.card V+2*Fintype.card E) ≤ 64+9*a
    omega
  have stack : (layout G a).stack+G.searchSteps ≤ (layout G a).table := by
    change 64+10*a+(Fintype.card V+2*Fintype.card E) ≤ 64+11*a
    omega
  obtain ⟨z,p,run,data,len,lo,fr⟩ := ready.walk fit.layout G.search_pending G.search_budget.le out stack
  rw [records_eq,List.append_nil] at data
  rw [records_eq] at len
  refine ⟨z,p,scan.seq run,data,len,lo,(e.union fr).mono Set.Subset.rfl (Set.union_subset ?_ ?_)⟩
  · exact Set.Ico_subset_Ico fit.layout.lo le_rfl
  exact Set.Ico_subset_Ico le_rfl fit.layout.endAt

def gatherAll : Block := .seq discover batch

theorem gatherAll_spec {c : ℝ} (fit : Room G w a) (h : Raw G a u.mem) (hdr : Header G a u)
    (bal : u.regs 5 = .inl (base a 5)) (dest : u.regs 6 = .inl (base a 6))
    (stop : u.regs 12 = .inl (base a 9)) (scale : u.regs 15 = .inr c)
    (src : At u (base a 5) d) (acc : At u (base a 6) f) :
    ∃ z : D, ExecWithin w gatherAll u z (walkTime G+(G.spanning.length*24+2)) ∧
      At z (base a 6) (f+c • G.treeRoute d) ∧
      ∀ j, j < base a 5 ∨ base a 14 ≤ j → z.mem j = u.mem j := by
  obtain ⟨v,p,scan,⟨ptr,data⟩,len,lo,fr⟩ := discover_spec fit h hdr
  have keep (i) (ok : i ∈ ({1,5,6,12,15} : Set (Fin 24))) : v.regs i = u.regs i := by
    simp at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl <;> exact fr.reg _ (by unfold LinkTable.work Discovery.scratch; decide)
  have n := h.vertices
  have m := h.edges
  have fit₀ := fit.fit
  have first : base a 5+Fintype.card V ≤ base a 6 := by norm_num [base]; omega
  have second : base a 6+Fintype.card E < base a 7 := by norm_num [base]; omega
  have last : base a 9 < 2^w := by norm_num [base]; omega
  have low (j) (lt : j < base a 7) : v.mem j = u.mem j := fr.mem _ (fun bad => lt.not_ge bad.1)
  rw [← len] at stop last
  obtain ⟨z,ex,_,ans,same⟩ := batch_spec (xs := moves G G.spanning) (d := d) (f := f)
    first (second.trans_le lo) last ((keep _ (by decide)).trans bal) ((keep _ (by decide)).trans dest)
    ((keep _ (by decide)).trans scale) ptr ((keep _ (by decide)).trans hdr.one)
    ((keep _ (by decide)).trans stop) data
    (fun x => (low _ (by dsimp only; have : loc x < Fintype.card V := (Fintype.equivFin V x).isLt; omega)).trans (src x))
    (fun x => (low _ (by dsimp only; have : loc x < Fintype.card E := (Fintype.equivFin E x).isLt; omega)).trans (acc x))
  rw [transfers_eq] at ans
  rw [moves,List.length_map] at ex
  refine ⟨z,scan.seq ex,ans,?_⟩
  intro j hj
  have : base a 7 ≤ base a 14 := by norm_num [base]; omega
  exact (same j (by omega)).trans (fr.mem j (by simp; omega))

end ForestScan
end GraphAlgorithms.Congestion.Network.Balance

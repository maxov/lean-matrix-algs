import Algorithms.Matrix.Workspace.Window
import Algorithms.Graph.FairFlow.ForestWalk

/-! Call forest construction and exact transfer in the final pass. Both sizes in the header depend only on the input dimensions. -/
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

open Registers

structure Source (G : Network V E) (a : ℕ) (s : Machine) : Prop where
  raw : Raw G a s.mem
  limit : get s 45 = .inl (base a 14+(arcs G a).length)
  top : get s 46 = .inl (base a 10+Fintype.card V)

omit [DecidableEq V] [DecidableEq E] in
theorem Source.reserve {l : Slot} {j : Page} (h : Source G a s) (e : Reserved a s t l j)
    (slots : 46 < l := by decide) (pages : 16 ≤ j := by decide) : Source G a t :=
  ⟨h.raw.keep (fun _ _ lt => e.mem _ (lt.trans_le (base_mono _ pages))),
    (e.regs _ (lt_trans (by decide) slots)).trans h.limit,(e.regs _ slots).trans h.top⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Source.update {j : Page} (h : Source G a s) (e : Changed a s t j)
    (ne : j < 9 ∨ 16 ≤ j) : Source G a t := by
  refine ⟨h.raw.keep ?_,(congrFun e.regs _).trans h.limit,(congrFun e.regs _).trans h.top⟩
  intro k lo hi
  apply e.mem
  rcases ne with le|le
  · exact .inr ((apart a le).trans lo)
  exact .inl (hi.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))

omit [DecidableEq V] [DecidableEq E] in
theorem Source.put {q : Slot} (h : Source G a s) (lo : 46 < q) (v : ℝ) :
    Source G a (Workspace.put s q v) :=
  ⟨h.raw,(get_other _ _ (lt_trans (by decide) lo).ne).trans h.limit,
    (get_other _ _ lo.ne).trans h.top⟩

def params : List (Fin 24 × Slot) :=
  [(0,32),(1,33),(2,slot 9),(3,slot 10),(4,46),(5,slot 5),(6,slot 6),
    (7,slot 9),(12,slot 9),(15,60),(19,slot 14),(20,45)]

def finish : Workspace.Program := invokeWith params gatherAll

theorem finish_spec {c : ℝ} (h : Inputs G C T w a s) (forest : Source G a s)
    (scaled : get s 60 = .inr c) (demand : Stored a s 5 (COO.flatten d))
    (acc : Stored a s 6 (COO.flatten f)) :
    ∃ t, ExecWithin w finish s t (12+(walkTime G+(G.spanning.length*24+2))) ∧
      Stored a t 6 (COO.flatten (f+c • G.treeRoute d)) ∧ Before a s t 5 ∧ PageRange a s t 60 16 20 := by
  let P (t : D) := At t (base a 6) (f+c • G.treeRoute d) ∧
    ∀ j, j < base a 5 ∨ base a 14 ≤ j → t.mem j = s.mem j
  have room : Room G w a := ⟨forest.raw.vertices,forest.raw.edges,h.ready.fit⟩
  obtain ⟨t,run,regs,out,mem⟩ := invokeWith_spec (r := 24) (P := P) (body := gatherAll)
    (cost := walkTime G+(G.spanning.length*24+2)) (args := params)
    h.ready.valid (by simp only [params,List.map_cons,List.map_nil]; decide)
    (by
      intro u same setup
      simp only [params,List.map_cons,List.map_nil,List.cons.injEq] at setup
      obtain ⟨z,o,b,k,r,bal,dest,ans,stop,rate,ptr,lim,_⟩ := setup
      have header : Header G a u := ⟨z.trans h.ready.zero,o.trans h.ready.one,
        b.trans (h.ready.ptr 9),k.trans (h.ready.ptr 10),r.trans forest.top,
        ans.trans (h.ready.ptr 9),ptr.trans (h.ready.ptr 14),lim.trans forest.limit⟩
      obtain ⟨v,ex,out,mem⟩ := gatherAll_spec room (by rw [same]; exact forest.raw) header
        (bal.trans (h.ready.ptr 5)) (dest.trans (h.ready.ptr 6))
        (stop.trans (h.ready.ptr 9)) (rate.trans scaled) (demand.at_index same) (acc.at_index same)
      exact ⟨v,ex,out,fun j hj => (mem j hj).trans (congrFun same j)⟩)
  have high (j : ℕ) (le : 64+32*a ≤ j) := mem j (.inr (by change 64+14*a ≤ j; omega))
  exact ⟨t,run,of_at_index out acc.size rfl,⟨regs,fun j lt => mem j (.inl lt),high⟩,
    fun i _ => congrFun regs i,fun j lo _ =>
      mem j (.inr ((base_mono _ (by decide : (14 : Page) ≤ 16)).trans lo)),high⟩

end ForestScan
end GraphAlgorithms.Congestion.Network.Balance

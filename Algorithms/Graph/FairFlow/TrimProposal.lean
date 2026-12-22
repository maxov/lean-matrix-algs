import Algorithms.Graph.FairFlow.SolveTrim
import Algorithms.Graph.FairFlow.ReturnTrim
import Algorithms.Graph.FairFlow.PruneCall

/-! Discharge the post-pruning trim contract using the solver and
price guarantees supplied by a measured visit. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
variable [DecidableEq V] [Fintype E] [DecidableEq E] {order : Fin m ≃ E}
    {tape : Tape V b (confidence b b)} {game : Block}
local notation "M" => Fintype.card E
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "top" => Incidences.limit a N M
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G ord q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}
open Regional SC
local notation "A₀" => x.vertices

def trimProposal (r b : ℕ) := trimWorkspace (solveTrim r b)
def trimRate (b : ℕ) := proposalRate b+103

theorem RoundFrame.trimProposal (h : live T s) (g : G.Input b)
    (data : WithTests G endAt w (HasTrimArcs G b) ps l A₀ T y s.mem)
    (space : l.supply+4*N+3+proposalSpace N M b ≤ endAt) :
    ∃ t, ExecWithin w (Traversal.trimProposal endAt b) s t (trimRate b*G.regionCharge b K x) ∧
      live T t ∧ TrimCut G b ps l A₀ T y t.mem ∧ Preserved l endAt s t := by
  let R := A₀ \ y.active
  let D := G.pruned ps b A₀ R
  let U := A₀ \ D
  let c := trimCaps G (last id ps) A₀ D b
  have sub : U ⊆ A₀ := sdiff_subset
  have le := h.level.le
  obtain ⟨nn,ready⟩ := h.ok.1.2.2 R
  have ok : G.ComputedCall (3/2) b ps U c nn := h.ok.2.1.2 R nn
  have game : G.Game (last id ps) A₀ (conductance b) T :=
    ⟨h.positive,(parameters g.pos K).1,by exact_mod_cast gameRounds_ge g.pos K⟩
  have size := G.induced_size A₀
  have nz := h.toCall.vertices
  have price := proposal_price g le sub (by omega) ready
    (δ := 1/2) (game.params.2.1.trans (by norm_num)) (by norm_num)
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at price
  have budget := proposal_space (U := U) (c := c) (G := G) le nn
  have card := card_le_univ A₀
  have ucard := card_le_card sub
  have low : l.limit ≤ l.supply := Nat.le_add_right ..
  have mask : l.mask+N = l.tmp := rfl
  have lim := h.toCall.bounds.2.2.2.bounds
  obtain ⟨t,go,fr,out,keep⟩ := h.withTrim (game := solveTrim endAt b)
    (H := x.vertices.card*21+42+proposalRate b*G.regionCharge b K x) (by omega)
    (fun mem => OutputsSlice mem l.supply (flags A₀ (leaves (G.candidate b ps U c nn).1))) (by
      intro u f ptr push
      have start : TrimStart u a top x.vertices.card N (l.pending+Indexed.GroupStream.size ys)
          l.supply l.mask ps.length :=
        ⟨⟨f.active.data.one,f.active.len⟩,f.active.data.zero,f.size,f.table,f.levels,f.dir,
          f.active.data.src,f.active.data.tmp,ptr⟩
      have below := f.toCall.bounds.2.1
      have input : TrimArcs G (last id ps) b l A₀ D s.mem := data.1
      have tables : TestTables G ps endAt w s.mem := data.2
      obtain ⟨v,run,nil,one,dst,result,safe⟩ := start.solve (c := c) sub f.weights f.active.data.head.1
        (flags_keep input.1 (fun i hi => push i (by omega)))
        (input.2.keep (by
          intro i j hj _
          have : l.supply ≤ trimAddress l.supply x.vertices.card i := by
            rcases i with _|(_|_) <;> simp [trimAddress]
            omega
          exact push j (by omega)))
        (tables.keep (fun i hi => push i (by omega))) g.pos le nz.2 ok
        (by omega) f.active.data.active (by omega) (by unfold trimKeys; omega)
      refine ⟨v,run.mono (Nat.add_le_add_left price _),?_,safe,result⟩
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact nil.trans f.active.data.zero.symm
      · exact one.trans f.active.data.one.symm
      exact dst.trans ptr.symm)
  refine ⟨t,go.mono ?_,fr,⟨flags_keep data.1.1 (fun i hi => keep i (by omega)),nn,out⟩,
    fun i hi => keep i (by omega)⟩
  rw [trimRate,Nat.add_mul,regionCharge]
  omega

theorem trimProposal_spec (g : G.Input b)
    (space : bound (top+N+N) N b+roundRegs.length+4*N+3+proposalSpace N M b ≤ endAt) :
    TrimPrep G ord b q a w (trimRate b) endAt
      (WithTests G endAt w (HasTrimArcs G b)) (TrimCut G b) (trimProposal endAt b) := by
  intro ps l x xs ys y d rounds fr data _
  have le : l.limit ≤ bound (top+N+N) N b := by rw [fr.layoutEq]; exact fits_level _ fr.level
  exact fr.trimProposal g data (by unfold Layout.supply; omega)

end GraphAlgorithms.Congestion.Network.Traversal

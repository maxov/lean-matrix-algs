import Algorithms.Graph.FairFlow.SolveMatch
import Algorithms.Graph.FairFlow.CompilePrune
import Algorithms.Graph.FairFlow.GameCandidate

/-! Pay for one solver invocation out of the measured visit.
Preserve the active set, layer history, root weights and split side
while replacing the projection with the new cut. -/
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
open Workspace
variable {j : ℕ} {L W : Finset V}

def matchProposal (p r b : ℕ) := useWorkspace (solveMatch p r b)
def matchRate (b : ℕ) := proposalRate b+93

def MatchOutput (G : Network V E) (b : ℕ) (ps : List (V → V)) (A W L : Finset V)
    (p d : ℕ) (s : D) :=
  let c := gameCaps G b (last id ps) A W L
  ∃ nn, let z := gameResult G b ps A W L nn
        let k := arcCount G A c nn
        let size := rowPitch A.card k ps.length
        s.regs 6 = .inl size ∧ s.regs 23 = .inl k ∧
          OutputsSlice s.mem d (flags A (leaves z.1)) ∧
          OutputsSlice s.mem (Segment.page (p+3) size 19)
            ((edges G (Fintype.equivFin E).symm (regionOrder A) c nn).map (fun e => .inr (z.2 e)))

theorem RoundFrame.matchProposal (h : live i s) (g : G.Input b) (lt : i ≤ T)
    (ptr : s.regs 22 = .inl (j+x.vertices.card))
    (data : TableCaps G b endAt w ps A₀ W L j s.mem)
    (lo : l.layers ≤ j) (hi : j+x.vertices.card+sideSpace x.vertices.card ≤ p)
    (space : p+3+proposalSpace N M b ≤ endAt) :
    ∃ t, ExecWithin w (Traversal.matchProposal p endAt b) s t (matchRate b*G.regionCharge b K x) ∧
      live i t ∧ t.regs 22 = .inl (j+x.vertices.card) ∧ MatchOutput G b ps A₀ W L p l.tmp t ∧
      HasSide ps A₀ W L j t.mem ∧
      ∀ k, (k < l.tmp ∨ l.limit ≤ k) → k < j+x.vertices.card ∨ endAt ≤ k → t.mem k = s.mem k := by
  let c := gameCaps G b (last id ps) A₀ W L
  let z := sideStart j x.vertices.card
  have depth := h.level.le
  obtain ⟨nn,ready⟩ := h.ok.1.2.1 W L
  have ok : G.ComputedCall (1+tolerance T) b ps A₀ c nn := h.ok.2.1.1 W L nn
  have size := G.induced_size A₀
  have nz := h.toCall.vertices
  have price := proposal_price g depth (Subset.refl A₀) (by omega) ready
    le_rfl (game_accuracy g.pos K).2
  have budget := proposal_space (U := A₀) (c := c) (G := G) depth nn
  have card := card_le_univ A₀
  have layer : l.layers = l.limit+10+1 := rfl
  have tmp : l.mask+N = l.tmp := rfl
  have lim : l.tmp+N = l.limit := rfl
  have endSide : z+4*x.vertices.card ≤ p := by unfold z sideStart; unfold sideSpace at hi; omega
  have addr : z = j+x.vertices.card+roundRegs.length := rfl
  let Q (u : D) := MatchOutput G b ps A₀ W L p l.tmp u ∧
    ∀ k, (k < l.tmp ∨ l.limit ≤ k) → (k < j+x.vertices.card ∨ z ≤ k) →
      k < p ∨ endAt ≤ k → u.mem k = s.mem k
  obtain ⟨t,go,fr,next,⟨v,⟨⟨nn',stride,num,cut,flow⟩,same⟩,pop⟩,_⟩ :=
    h.protectState (game := solveMatch p endAt b)
      (H := x.vertices.card*7+33+proposalRate b*G.regionCharge b K x)
      lt ptr (low := l.tmp) (by omega) (by omega) (by omega) Q (by
        intro u f atSide push
        have start : ProposalStart u a top x.vertices.card N (l.pending+Indexed.GroupStream.size ys)
            z l.tmp ps.length :=
          ⟨⟨f.active.data.one,f.active.len⟩,f.active.data.zero,f.size,f.table,f.levels,f.dir,
            f.active.data.src,f.active.data.tmp,atSide⟩
        have below := f.toCall.bounds.2.1
        have bounds := f.toCall.bounds.2.2.2.bounds
        have active := f.active.data.active
        have cols : SpokeRows A₀ c (z+x.vertices.card) u.mem := by
          intro k
          apply Algebraic.Record.keepSlice (data.1.2 k)
          intro j hj _
          apply push.mem
          change z+x.vertices.card+_ ≤ j at hj
          simp only [Set.mem_Ico]
          omega
        have tables : TestTables G ps endAt w s.mem := data.2
        obtain ⟨v,run,nil,one,dst,stride,num,cut,flow,safe⟩ := start.matching f.weights
          f.active.data.head.1 cols (tables.keep fun i hi => push.mem i (by simp; omega))
          g.pos depth nz.2 ok (by omega) (by omega) (by omega) endSide (by omega)
        refine ⟨v,run.mono (Nat.add_le_add_left price _),?_,fun k hk => safe k (by omega) (by omega),
          ⟨nn,stride,num,cut,flow⟩,fun k hk hv hp =>
            (safe k (by omega) hp).trans (push.mem k (by simp; omega))⟩
        intro i hi
        simp at hi
        rcases hi with rfl|rfl|rfl
        · exact nil.trans f.active.data.zero.symm
        · exact one.trans f.active.data.one.symm
        exact dst.trans atSide.symm)
  refine ⟨t,go.mono ?_,fr,next,⟨nn',(pop.reg 6 (by decide)).trans stride,
    (pop.reg 23 (by decide)).trans num,by rwa [pop.mem_eq],by rwa [pop.mem_eq]⟩,?_,?_⟩
  · have : roundRegs.length = 15 := rfl
    rw [matchRate,Nat.add_mul,regionCharge]
    omega
  · unfold HasSide
    rw [pop.mem_eq]
    apply Algebraic.Record.keepSlice data.1.1
    intro k hk gk
    rw [flags,column_length] at gk
    exact same k (by omega) (by omega) (by omega)
  intro k hk gk
  rw [pop.mem_eq]
  exact same k hk (by omega) (by omega)

end GraphAlgorithms.Congestion.Network.Traversal

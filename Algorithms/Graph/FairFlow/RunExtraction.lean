import Algorithms.Graph.FairFlow.ExtractFlow
import Algorithms.Graph.FairFlow.ExtractMatch
import Algorithms.Graph.FairFlow.ForestTables

/-! Discharge the matching extractor obligation for every reached
game round. The caller's stack frame and tables survive the call. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w a p endAt dst o : ℕ}
variable [DecidableEq V] [Fintype E] [DecidableEq E]
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "top" => Incidences.limit a N M
open Regional SC Workspace
local notation "park" => testLimit endAt b N
local notation "L₀" => initialLayout V E

def extractionRate (b : ℕ) := useRate b+214

theorem runExtraction (g : G.Input b) (before : dst+roundRegs.length+3*(N+2*M) ≤ p)
    (sep : p+3+proposalSpace N M b ≤ o) (high : o+forestSpace V E b ≤ endAt)
    (room : park+(L₀).scratch < 2^w) :
    Extracts G b q a w (extractionRate b) dst p endAt
      (useWorkspace (extractFlow V E b p o park (dst+roundRegs.length)))
      (ForestTables G endAt b w) := by
  intro ps l x xs ys i W L j s h sub _ low hi ptr active weights side result tables
  obtain ⟨nn,stride,_,cut,flow⟩ := result
  let c := gameCaps G b (last id ps) x.vertices W L
  let ans := gameResult G b ps x.vertices W L nn
  let m := arcCount G x.vertices c nn
  let pitch := rowPitch x.vertices.card m ps.length
  have budget : Segment.space pitch+N ≤ proposalSpace N M b :=
    proposal_space (U := x.vertices) (c := c) (G := G) h.level.le nn
  have dim := (pitch_bounds x.vertices.card m ps.length).1
  have pg := Segment.page_bounds (p+3) pitch 19
  have levels : ps.length+1 ≤ pitch :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < x.vertices.card+3)).trans dim
  have above : endAt ≤ park := by unfold testLimit; omega
  have size := G.induced_size x.vertices
  have nz := h.toCall.vertices
  have card := card_le_univ x.vertices
  have layer : l.layers = l.limit+10+1 := rfl
  have tmp : l.mask+N = l.tmp := rfl
  have lim : l.tmp+N = l.limit := rfl
  unfold sideSpace at hi
  let Q (mem : ℕ → ℕ ⊕ ℝ) := OutputsSlice mem (dst+roundRegs.length)
    (localCells x.vertices (transfersIn G (last id ps) x.vertices W L (conductance b) ans.1 ans.2))
  obtain ⟨t,go,frame,_,out,keep⟩ := h.protect
    (game := extractFlow V E b p o park (dst+roundRegs.length))
    (H := (90*G.regionSize x.vertices+81)+(73+useRate b*G.regionSize x.vertices)) i.isLt.le ptr
    (by omega) (by omega) Q (by
      intro u f atSide push
      have start : ProposalStart u a top x.vertices.card N (l.pending+Indexed.GroupStream.size ys)
          (j+x.vertices.card+roundRegs.length) (l.mask+N) ps.length :=
        ⟨⟨f.active.data.one,f.active.len⟩,f.active.data.zero,f.size,f.table,f.levels,f.dir,
          f.active.data.src,f.active.data.tmp,atSide⟩
      have below := f.toCall.bounds.2.1
      have bounds := f.toCall.bounds.2.2.2.bounds
      have act := f.active.data.active
      have stable (k) (hk : k < j+x.vertices.card ∨ j+x.vertices.card+roundRegs.length ≤ k) :
          u.mem k = s.mem k := push.mem k (by simp; omega)
      have pass {v} {cells : Cells} (buf : OutputsSlice s.mem v cells)
          (left : v+cells.length ≤ j+x.vertices.card ∨ j+x.vertices.card+roundRegs.length ≤ v) :
          OutputsSlice u.mem v cells :=
        Algebraic.Record.keepSlice buf (fun k lo hi => stable k (by omega))
      have good := (h.ok.2.1.1 W L nn).fair
      have empty := (reserveForest_spec (G := G) room).stable _ u.mem tables.2
        (fun k hk => stable k (by omega))
      have src : OutputsSlice u.mem (Segment.page (p+3) pitch 19)
          ((edges G ord (regionOrder x.vertices) c nn).map (fun e => .inr (ans.2 e))) :=
        pass flow (.inr (by omega))
      obtain ⟨v,run,data,reg,safe⟩ := start.extract (W := W) (L := L) (ps := ps)
        (k := j) (z := l.mask) (dst := dst+roundRegs.length) (p := p) (o := o)
        f.weights f.active.data.head.1 g sub (by omega) good
        ((push.reg 6 (by decide)).trans stride) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by change p+3+Segment.space pitch ≤ o; omega)
        (by omega) (by omega) (by omega) room
        (pass active (.inl (by rw [flags,column_length]; omega)))
        (pass weights (.inl (by rw [charges_length]))) (pass side (.inr le_rfl))
        (pass cut (.inl (by rw [flags,column_length]; omega))) src empty
      exact ⟨v,run,reg,fun a ha => safe a (by omega),data⟩)
  refine ⟨t,go.mono ?_,frame,⟨nn,out⟩,keep⟩
  rw [extractionRate,regionCharge,Nat.add_mul,Nat.mul_add]
  have : roundRegs.length = 15 := rfl
  omega

end GraphAlgorithms.Congestion.Network.Traversal

import Algorithms.Graph.FairFlow.WeighTrim
import Algorithms.Graph.FairFlow.TrimSpokes

/-! The trim solver receives the surviving flags and all three arc
columns above the saved game registers. -/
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
local notation "top" => Incidences.limit a N m
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}
variable {R : Finset V}

def TrimArcs (G : Network V E) (P : V → V) (b : ℕ) (l : Layout (Fintype.card V))
    (A R : Finset V) (mem : ℕ → ℕ ⊕ ℝ) :=
  OutputsSlice mem l.mask (flags A (A \ R)) ∧
    SpokesOn A (A \ R) (trimCaps G P A R b) (trimAddress l.supply A.card) mem

theorem RoundFrame.trimArcs (h : live T s) (sub : R ⊆ x.vertices)
    (data : TrimColumns G (last id ps) l x.vertices (x.vertices \ R) s.mem)
    (space : l.supply+3*x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w (trimWorkspace (trimSpokesBlock b)) s t (78*G.regionCharge b K x) ∧
      live T t ∧ TrimArcs G (last id ps) b l x.vertices R t.mem ∧ Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  obtain ⟨⟨flags',supply⟩,mass,root⟩ := data
  rw [Finset.sdiff_sdiff_eq_self sub] at supply
  unfold WeightAt at root mass
  simp only [weightOffset,trimValue,↓reduceIte,Bool.false_eq_true,← Nat.add_assoc] at root mass
  obtain ⟨t,go,f,out,keep⟩ := h.withTrim (game := trimSpokesBlock b)
    (H := 27*x.vertices.card+17) (by omega)
    (SpokesOn x.vertices (x.vertices \ R) (trimCaps G (last id ps) x.vertices R b)
      (trimAddress l.supply x.vertices.card)) (by
      intro d fr ptr push
      obtain ⟨u,run,cols,safe⟩ := trimSpokesBlock_spec (s := d) b
        ⟨fr.active.data.one,fr.active.len⟩ ptr (space.trans_lt h.room)
        (Algebraic.Record.keepSlice supply (fun j hj _ => push j (.inr hj)))
        (Algebraic.Record.keepSlice mass (fun j hj _ => push j (by omega)))
        (Algebraic.Record.keepSlice root (fun j hj _ => push j (by omega)))
      exact ⟨u,run,Frame.savedList run _ (by rfl),fun j hj => safe j (by omega),cols⟩)
  have := G.induced_size x.vertices
  exact ⟨t,go.mono (by rw [regionCharge]; omega),f,
    ⟨flags_keep flags' (fun j hj => keep j (by omega)),out⟩,fun j hj => keep j (by omega)⟩

def buildTrimArcs (b : ℕ) := weighTrim.seq (trimWorkspace (trimSpokesBlock b))

def HasTrimArcs (G : Network V E) (b : ℕ) : GameMemory V :=
  fun ps l A _ y => TrimArcs G (last id ps) b l A (G.pruned ps b A (A \ y.active))

theorem prepareTrimArcs (space : bound (top+N+N) N b+roundRegs.length+3*N ≤ endAt) :
    TrimPrep G order b q a w 252 endAt (Resupplied G b) (HasTrimArcs G b) (buildTrimArcs b) := by
  intro ps l x xs ys y d rounds h data _
  have le : l.limit ≤ bound (top+N+N) N b := by rw [h.layoutEq]; exact fits_level _ h.level
  have size := card_le_univ x.vertices
  have fit : l.supply+3*x.vertices.card ≤ endAt := by unfold Layout.supply; omega
  have sub : G.pruned ps b x.vertices (x.vertices \ y.active) ⊆ x.vertices := by
    rw [pruned_eq]
    exact union_subset sdiff_subset inter_subset_right
  obtain ⟨v,go,fr,cols,prev⟩ := h.weighTrim sdiff_subset data fit
  obtain ⟨u,run,f,out,keep⟩ := fr.trimArcs sub cols fit
  exact ⟨u,(go.seq run).mono (by omega),f,out,fun j hj => (keep j hj).trans (prev j hj)⟩

end GraphAlgorithms.Congestion.Network.Traversal

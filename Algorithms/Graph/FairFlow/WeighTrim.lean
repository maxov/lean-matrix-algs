import Algorithms.Graph.FairFlow.TrimWeights

/-! Consecutive trimming columns share the same saved-register area.
After each scan the earlier columns are still available. -/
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
variable {W : Finset V}

def WeightAt (G : Network V E) (P : V → V) (l : Layout (Fintype.card V))
    (A W : Finset V) (res : Bool) (mem : ℕ → ℕ ⊕ ℝ) :=
  OutputsSlice mem (l.supply+weightOffset res A.card) (column A (trimValue G P A W res))

theorem RoundFrame.trimWeight (res : Bool) (h : live T s) (sub : W ⊆ x.vertices)
    (act : OutputsSlice s.mem l.mask (flags x.vertices W))
    (space : l.supply+3*x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w (trimWorkspace (Traversal.trimWeight res)) s t
        (87*G.regionCharge b K x) ∧ live T t ∧
      WeightAt G (last id ps) l x.vertices W res t.mem ∧
      ∀ j, j < l.limit ∨ l.supply ≤ j ∧ j < l.supply+weightOffset res x.vertices.card ∨
        endAt ≤ j → t.mem j = s.mem j := by
  let p := l.supply+weightOffset res x.vertices.card
  have bound := h.toCall.bounds.2.2.2.bounds
  have range : l.supply ≤ p ∧ p+x.vertices.card ≤ endAt := by
    cases res <;> simp only [p,weightOffset,↓reduceIte,Bool.false_eq_true] <;> omega
  obtain ⟨t,go,f,⟨out,lower⟩,keep⟩ := h.withTrim (game := Traversal.trimWeight res)
    (H := 32*G.regionSize x.vertices+26) (by omega)
    (fun m => WeightAt G (last id ps) l x.vertices W res m ∧
      ∀ j, l.supply ≤ j → j < p → m j = s.mem j) (by
      intro d fr ptr push
      have flags' := flags_keep (t := d) act (fun j hj => push j (by omega))
      obtain ⟨u,run,addr,rest,data⟩ := trimWeight_spec res fr ptr sub flags' space
      refine ⟨u,run,?_,fun j hj => rest j (by omega),data,
        fun j lo hi => (rest j (.inl hi)).trans (push j (.inr lo))⟩
      intro j hj
      simp at hj
      rcases hj with rfl|rfl|rfl
      · exact Frame.saved run 0 (by cases res <;> decide)
      · exact Frame.saved run 1 (by cases res <;> decide)
      exact addr.trans ptr.symm)
  refine ⟨t,go.mono (by unfold regionCharge; omega),f,out,?_⟩
  rintro j (lo|⟨le,hi⟩|hi)
  · exact keep j (.inl lo)
  · exact lower j le hi
  exact keep j (.inr hi)

def weighTrim := (trimWorkspace (trimWeight false)).seq (trimWorkspace (trimWeight true))

def TrimColumns (G : Network V E) (P : V → V) (l : Layout (Fintype.card V))
    (A W : Finset V) (mem : ℕ → ℕ ⊕ ℝ) :=
  SupplyFor G l A W mem ∧ WeightAt G P l A W false mem ∧ WeightAt G P l A W true mem

theorem RoundFrame.weighTrim (h : live T s) (sub : W ⊆ x.vertices)
    (input : SupplyFor G l x.vertices W s.mem) (space : l.supply+3*x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w Traversal.weighTrim s t (174*G.regionCharge b K x) ∧ live T t ∧
      TrimColumns G (last id ps) l x.vertices W t.mem ∧ Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  obtain ⟨d,go,fr,mass,prev⟩ := h.trimWeight false sub input.1 space
  have md := flags_keep (t := d) input.1 (fun j hj => prev j (.inl (by omega)))
  obtain ⟨u,run,ready,root,keep⟩ := fr.trimWeight true sub md space
  simp only [weightOffset,↓reduceIte,Bool.false_eq_true] at prev keep
  refine ⟨u,(go.seq run).mono (by omega),ready,
    ⟨⟨flags_keep md (fun j hj => keep j (.inl (by omega))),?_⟩,?_,root⟩,
    fun j hj => (keep j (by omega)).trans (prev j (by omega))⟩
  · apply Algebraic.Record.keepSlice input.2
    rw [column_length]
    exact fun j lo hi => (keep j (by omega)).trans (prev j (by omega))
  apply Algebraic.Record.keepSlice mass
  simp only [column_length,weightOffset,↓reduceIte,Bool.false_eq_true]
  exact fun j lo hi => keep j (by omega)

end GraphAlgorithms.Congestion.Network.Traversal

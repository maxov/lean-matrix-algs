import Algorithms.Graph.FairFlow.TrimArcCall
import Algorithms.Graph.FairFlow.ExpandCut
import Algorithms.Graph.FairFlow.Theory.CandidateCut

/-! The regional solver need only report the padded source side on
the leaves. Expansion and the return pointer are supplied here. -/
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

def CutFor (G : Network V E) (b : ℕ) (ps : List (V → V)) (l : Layout (Fintype.card V))
    (A U : Finset V) (c : Option Bool → V → ℝ) (mem : ℕ → ℕ ⊕ ℝ) :=
  OutputsSlice mem l.mask (flags A U) ∧
    ∃ nn, OutputsSlice mem l.supply (flags A (leaves (G.candidate b ps U c nn).1))

def TrimCut (G : Network V E) (b : ℕ) : GameMemory V :=
  fun ps l A _ y =>
    let R := G.pruned ps b A (A \ y.active)
    CutFor G b ps l A (A \ R) (trimCaps G (last id ps) A R b)

def trimPointer : Block :=
  .seq (.op (.alu .wordAdd 6 ![18,3])) <| .seq (.op (.const 10 (.word roundRegs.length)))
    (.op (.alu .wordAdd 6 ![6,10]))

theorem RoundFrame.trimPointer (h : live T s) (space : l.supply ≤ endAt) :
    ∃ t, Exec w Traversal.trimPointer s t 3 ∧ live T t ∧ t.regs 6 = .inl l.supply ∧
      t.mem = s.mem := by
  have fit := space.trans_lt h.room
  have base := exec_wordAdd (dst := 6) h.active.data.tmp h.size (h.toCall.bounds.2.2.2 : l.limit < 2^w)
  have step : ∃ t, Exec w Traversal.trimPointer s t 3 ∧ t.regs 6 = .inl l.supply ∧
      t.mem = s.mem := by
    unfold Traversal.trimPointer
    exact ⟨_,base.seq <| thenDo 1 (exec_word (n := roundRegs.length)
      (by unfold Layout.supply at fit; omega))
      (exec_wordAdd (u := l.limit) (v := roundRegs.length) rfl rfl fit),rfl,rfl⟩
  obtain ⟨t,go,out,mem⟩ := step
  exact ⟨t,go,h.recover go.within (List.map_eq_map_iff.mpr
    (Frame.savedList go.within _ (by decide))) (by decide) (fun j _ => congrFun mem j),out,mem⟩

def returnTrim := (trimWorkspace expandCut).seq trimPointer

theorem returnTrim_spec (space : bound (top+N+N) N b+roundRegs.length+N ≤ endAt) :
    CompactTrims G order b q a w 69 endAt (TrimCut G b) returnTrim := by
  let _ : FairRoutine V E := computedRoutine b
  intro ps l x xs ys y d rounds h data _
  obtain ⟨act,nn,cut⟩ := data
  have le := h.toCall.bounds.2.2.2.bounds
  have low : l.limit ≤ l.supply := Nat.le_add_right ..
  have tmp : l.tmp = l.mask+N := rfl
  have size := card_le_univ x.vertices
  have below : l.limit ≤ bound (top+N+N) N b := by rw [h.layoutEq]; exact fits_level _ h.level
  have fit : l.supply+x.vertices.card ≤ endAt := by unfold Layout.supply; omega
  let R := G.pruned ps b x.vertices (x.vertices \ y.active)
  let S := (G.candidate b ps (x.vertices \ R) (trimCaps G (last id ps) x.vertices R b) nn).1
  obtain ⟨v,go,fr,out,keep⟩ := h.withTrim (game := expandCut)
    (H := x.vertices.card*12+5) (by omega)
    (fun m => OutputsSlice m l.supply (flags x.vertices (expanded x.vertices R S))) (by
      intro u f ptr push
      obtain ⟨t,run,col,rest⟩ := expandCut_spec (S := S) candidate_leaves
        ⟨f.active.data.one,f.active.len⟩ f.size f.active.data.tmp ptr (by omega)
        (fit.trans_lt h.room) (flags_keep act (fun j hj => push j (by omega)))
        (Algebraic.Record.keepSlice cut (fun j hj _ => push j (.inr hj)))
      exact ⟨t,run,Frame.savedList run _ (by decide),fun j hj => rest j (by omega),col⟩)
  obtain ⟨u,run,ready,ptr,mem⟩ := fr.trimPointer (by omega)
  have := G.induced_size x.vertices
  refine ⟨u,l.supply,(go.seq run.within).mono (by unfold regionCharge; omega),ready.active,
    ready.weighed,ready.size,ptr,by omega,fit,?_,fun j hj => (congrFun mem j).trans (keep j (by omega))⟩
  rw [mem,h.ok.2.1.trim_candidate (Nat.zero_lt_of_lt h.level) _ nn]
  exact out

end GraphAlgorithms.Congestion.Network.Traversal

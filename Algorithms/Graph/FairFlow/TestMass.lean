import Algorithms.Graph.FairFlow.MassStep

/-! Test the strict complement of the game's stopping condition.
At exact equality no new matching is needed. -/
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

def thresholdMass : Block :=
  .seq (.op (.const 9 (.rational (11/12)))) (.op (.alu .mul 9 ![9,8]))

def testMass := massStep.seq thresholdMass

theorem RoundFrame.test (h : live i s) (lt : i < T) (sub : y.active ⊆ x.vertices)
    (state : represented G endAt ps l x.vertices i y s.mem) :
    ∃ t, ExecWithin w testMass s t (38*G.regionSize x.vertices+74) ∧ live i t ∧
      t.regs 9 = .inr (11/12*G.weight (last id ps) x.vertices) ∧
      t.regs 10 = .inr (∑ v ∈ y.active, G.rootWeight (last id ps) x.vertices v) ∧
      represented G endAt ps l x.vertices i y t.mem ∧
      (∀ j, j < l.limit ∨ endAt ≤ j → t.mem j = s.mem j) ∧
      ∃ r, t.mem l.header = .inl r ∧ l.layers ≤ r ∧ r+x.vertices.card ≤ endAt ∧
        OutputsSlice t.mem r (charges G (last id ps) x.vertices) := by
  obtain ⟨v,run,frame,amount,stored,safe,ptr⟩ := h.measureMass lt sub state
  have rate := exec_rational (s := v) (dst := 9) w (11/12)
  rw [show ((11/12 : ℚ) : ℝ) = 11/12 by norm_num] at rate
  have mul := exec_mul (s := v.set 9 (.inr (11/12))) (dst := 9) (a := 9) (b := 8)
    (w := w) (x := 11/12) (y := G.weight (last id ps) x.vertices) rfl frame.weighed.parent
  have go := (rate.seq mul).within
  have fixed := List.map_eq_map_iff.mpr (Frame.savedList go savedRound (by rfl))
  exact ⟨_,(run.seq go).mono (by omega),frame.recover go fixed (by rfl) (fun _ _ => rfl),
    rfl,amount,stored,safe,ptr⟩

omit [Fintype V] [DecidableEq E] in
theorem stopped_iff {P : V → V} {W : Finset V} :
    G.stopped P A W ↔ (∑ v ∈ W, G.rootWeight P A v) ≤ 11/12*G.weight P A := by
  unfold stopped
  constructor <;> intro h <;> linarith

omit [DecidableEq E] in
theorem represented.later (h : represented G endAt ps l A i y s.mem) :
    represented G endAt ps l A (i+1) y s.mem := by
  obtain ⟨⟨⟨ls,j,hist,len,atPtr,eq,data,room⟩⟩,mask⟩ := h
  exact ⟨⟨ls,j,hist,len.trans (Nat.le_succ _),atPtr,eq,data,room⟩,mask⟩

end GraphAlgorithms.Congestion.Network.Traversal

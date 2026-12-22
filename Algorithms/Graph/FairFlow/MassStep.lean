import Algorithms.Graph.FairFlow.ComputeMass
import Algorithms.Graph.FairFlow.PlayLayers

/-! Take the active mass without disturbing the projection, the
history, or the traversal. The mass is returned in register 10. -/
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

def massStep : Block :=
  .seq (.op (.alu .wordAdd 22 ![18,3])) (Algebraic.Record.withSaved 22 1 massRegs computeMass)

theorem RoundFrame.validMass (h : live i s) (lt : i ≤ T) :
    Algebraic.Record.Valid w (massRegs.map s.regs) := by
  have fit := h.toCall.countFit
  have row := drawBase_le q N ⟨ps.length,h.level⟩ ⟨depth b-x.remaining,by
    have := h.remaining
    have := h.depthBound
    omega⟩
  have step := Nat.mul_le_mul_right N lt
  have whole := h.space
  have le := h.toCall.bounds
  have size := le.2.2.2.bounds
  have high : l.limit < 2^w := le.2.2.2
  intro v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  by_cases a : j = 20
  · subst j
    rw [h.draw]
    exact decide_eq_true (by dsimp only at row; omega : drawBase q b N ps.length
      (depth b-x.remaining)+i*N < 2^w)
  by_cases c : j = 21
  · subst j
    rw [h.rounds]
    exact decide_eq_true (by omega : T-i < 2^w)
  apply h.valid
  apply List.mem_map_of_mem
  simp [massRegs] at hj
  simp [savedRound]
  tauto

theorem RoundFrame.measureMass (h : live i s) (lt : i < T) (sub : y.active ⊆ x.vertices)
    (state : represented G endAt ps l x.vertices i y s.mem) :
    ∃ t, ExecWithin w massStep s t (38*G.regionSize x.vertices+72) ∧ live i t ∧
      t.regs 10 = .inr (∑ v ∈ y.active, G.rootWeight (last id ps) x.vertices v) ∧
      represented G endAt ps l x.vertices i y t.mem ∧
      (∀ j, j < l.limit ∨ endAt ≤ j → t.mem j = s.mem j) ∧
      ∃ r, t.mem l.header = .inl r ∧ l.layers ≤ r ∧ r+x.vertices.card ≤ endAt ∧
        OutputsSlice t.mem r (charges G (last id ps) x.vertices) := by
  obtain ⟨⟨⟨ls,r,hist,len,addr,eq,data,space⟩⟩,mask⟩ := state
  have low : l.layers ≤ r := (Nat.le_add_right ..).trans_eq eq
  have hd : l.header = l.limit+massRegs.length := rfl
  have next : l.layers = l.header+1 := rfl
  have le := h.toCall.bounds.2.2.2.bounds
  have lim := h.room
  have add := exec_wordAdd (dst := 22) h.active.data.tmp h.size (by omega : l.limit < 2^w)
  let u := s.set 22 (.inl l.limit)
  have saved : massRegs.map u.regs = massRegs.map s.regs := rfl
  have start : live i u :=
    h.recover add.within rfl (by rfl) (fun _ _ => rfl)
  let Q (v : D) := v.regs 10 = .inr (∑ j ∈ y.active, G.rootWeight (last id ps) x.vertices j) ∧
    OutputsSlice v.mem r (charges G (last id ps) x.vertices) ∧
    ∀ j, (j < l.limit ∨ l.header ≤ j) → (j < r ∨ endAt ≤ j) → v.mem j = s.mem j
  obtain ⟨t,run,_,regs,v,⟨mass,out,keep⟩,rest⟩ := Algebraic.Record.withSavedAt_spec
    (s := u) (ptr := 22) (one := 1) (p := l.limit) (w := w) (body := computeMass)
    (b := 38*G.regionSize x.vertices+31) massRegs rfl h.active.data.one
    (by decide) (by decide) (by decide) (by decide) (by omega) (by rw [saved]; exact h.validMass lt.le)
    Q (by
      intro d ptr push
      have same (j) (hj : j < l.limit ∨ l.header ≤ j) : d.mem j = s.mem j :=
        push.mem j (by simp; omega)
      have frame : live i d := by
        apply start.retain _ _ (fun j hj => same j (by omega))
        all_goals
          intro j hj
          apply push.reg
          simp [savedRound] at hj
          grind
      have flags' := flags_keep (t := d) mask (fun j hj => same j (by omega))
      obtain ⟨z,go,amount,back,values,safe⟩ :=
        computeMass_spec frame ptr sub ((same _ (by omega)).trans addr) low space flags'
      exact ⟨z,go,back.trans ptr.symm,Frame.saved go 1 (by decide),
        fun j _ hj => safe j (.inl (by omega)),amount,values,
        fun j a b => (safe j (by omega)).trans (same j a)⟩)
  have go : ExecWithin w massStep s t (38*G.regionSize x.vertices+72) :=
    (add.within.seq run).mono (by rw [show massRegs.length = 10 from rfl]; omega)
  have safe (j) (hj : j < l.limit ∨ endAt ≤ j) : t.mem j = s.mem j :=
    (congrFun rest.mem_eq _).trans (keep _ (by omega) (by omega))
  have atPtr : t.mem l.header = .inl r :=
    (congrFun rest.mem_eq _).trans ((keep _ (by omega) (by omega)).trans addr)
  have fr := Frame.savedList go [0,1,14,16,17,18,19] (by decide)
  have k := List.map_eq_map_iff.mp (regs.trans saved)
  refine ⟨t,go,h.retain ?_ ?_ (fun j hj => safe j (by omega)),
    (rest.reg 10 (by decide)).trans mass,⟨⟨ls,r,hist,len,atPtr,eq,?_,space⟩,
    flags_keep mask (fun j hj => safe j (by omega))⟩,safe,r,atPtr,low,space,by rw [rest.mem_eq]; exact out⟩
  · intro j hj
    simp [savedRound] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact k _ (by decide) | exact fr _ (by decide)
  · intro j hj
    simp at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact k _ (by decide) | exact fr _ (by decide)
  rw [rest.mem_eq]
  exact Algebraic.Record.keepSlice data (fun j a b => keep j (by omega) (by omega))

end GraphAlgorithms.Congestion.Network.Traversal

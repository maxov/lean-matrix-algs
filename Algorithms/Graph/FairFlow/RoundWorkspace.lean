import Algorithms.Graph.FairFlow.MassStep

/-! Calls that use the entire tournament register file save all live
round registers above the caller's arrays. The callee sees its scratch
address in register 22 and returns its result in memory. -/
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

def roundRegs : List Reg := savedRound ++ [17,18,19,20,21]

theorem RoundFrame.validAll (h : live i s) (lt : i ≤ T) :
    Algebraic.Record.Valid w (roundRegs.map s.regs) := by
  have low := h.toCall.bounds.2.2.2.bounds
  have high : l.limit < 2^w := h.toCall.bounds.2.2.2
  have stack := stack_end (l := l) h.active.fits.2
  have cursor := (Stack.records_iff.mp h.active.tail).1
  have written := h.active.data.prefix
  intro v hv
  rw [roundRegs,List.map_append,List.mem_append] at hv
  rcases hv with old | other
  · exact h.valid v old
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp other
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · rw [cursor]; exact decide_eq_true (by omega)
  · rw [h.active.data.tmp]; exact decide_eq_true (by omega)
  · rw [h.active.data.dst]; exact decide_eq_true (by omega)
  · exact h.validMass lt _ (List.mem_map_of_mem (by decide : (20 : Reg) ∈ massRegs))
  exact h.validMass lt _ (List.mem_map_of_mem (by decide : (21 : Reg) ∈ massRegs))

def useWorkspace (body : Block) := Algebraic.Record.withSaved 22 1 roundRegs body

theorem RoundFrame.protectState {low : ℕ} (h : live i s) (lt : i ≤ T)
    (ptr : s.regs 22 = .inl r) (lo : l.mask ≤ low) (hi : low ≤ r) (room : r+roundRegs.length ≤ endAt)
    (Q : D → Prop)
    (run : ∀ d, live i d → d.regs 22 = .inl (r+roundRegs.length) →
      Frame (M := real) {22} (Set.Ico r (r+roundRegs.length)) s d →
      ∃ u, ExecWithin w game d u H ∧
        (∀ j ∈ ([0,1,22] : List Reg), u.regs j = d.regs j) ∧
        (∀ j, j < low ∨ (r ≤ j ∧ j < r+roundRegs.length) ∨ endAt ≤ j → u.mem j = d.mem j) ∧ Q u) :
    ∃ t, ExecWithin w (useWorkspace game) s t (H+4*roundRegs.length) ∧ live i t ∧
      t.regs 22 = .inl r ∧
      (∃ u, Q u ∧ Frame (M := real) (insert 22 {j | j ∈ roundRegs}) ∅ u t) ∧
      ∀ j, j < low ∨ endAt ≤ j → t.mem j = s.mem j := by
  obtain ⟨t,go,addr,regs,u,⟨out,zero,one,safe⟩,rest⟩ :=
    Algebraic.Record.withSavedAt_spec (w := w) (body := game) (b := H)
      roundRegs ptr h.active.data.one (by decide) (by decide) (by decide) (by decide)
      (room.trans_lt h.room) (h.validAll lt)
      (fun u => Q u ∧ u.regs 0 = s.regs 0 ∧ u.regs 1 = s.regs 1 ∧
        ∀ j, j < low ∨ endAt ≤ j → u.mem j = s.mem j) (by
        intro d next push
        have fr : live i d := by
          refine h.retain ?_ ?_ (fun j hj => push.mem j (by simp; omega))
          · exact fun j hj => push.reg j (by simp [savedRound] at hj; grind)
          exact fun j hj => push.reg j (by simp at hj; grind)
        obtain ⟨u,exec,keep,mem,result⟩ := run d fr next push
        exact ⟨u,exec,keep 22 (by decide),keep 1 (by decide),
          fun j hj lt => mem j (.inr (.inl ⟨hj,lt⟩)),result,
          (keep 0 (by decide)).trans (push.reg 0 (by decide)),
          (keep 1 (by decide)).trans (push.reg 1 (by decide)),
          fun j hj => (mem j (by omega)).trans (push.mem j (by simp; omega))⟩)
  have same (j) (hj : j < low ∨ endAt ≤ j) : t.mem j = s.mem j :=
    (congrFun rest.mem_eq j).trans (safe j hj)
  have k := List.map_eq_map_iff.mp regs
  refine ⟨t,go,h.retain (fun j hj => k j (List.mem_append_left _ hj)) ?_
    (fun j hj => same j (by omega)),addr.trans ptr,⟨u,out,rest⟩,same⟩
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (rest.reg 0 (by decide)).trans zero
  · exact (rest.reg 1 (by decide)).trans one
  all_goals exact k _ (by decide)

theorem RoundFrame.protectFrom {low : ℕ} (h : live i s) (lt : i ≤ T)
    (ptr : s.regs 22 = .inl r) (lo : l.mask ≤ low) (hi : low ≤ r) (room : r+roundRegs.length ≤ endAt)
    (Q : (ℕ → ℕ ⊕ ℝ) → Prop)
    (run : ∀ d, live i d → d.regs 22 = .inl (r+roundRegs.length) →
      Frame (M := real) {22} (Set.Ico r (r+roundRegs.length)) s d →
      ∃ u, ExecWithin w game d u H ∧
        (∀ j ∈ ([0,1,22] : List Reg), u.regs j = d.regs j) ∧
        (∀ j, j < low ∨ (r ≤ j ∧ j < r+roundRegs.length) ∨ endAt ≤ j → u.mem j = d.mem j) ∧ Q u.mem) :
    ∃ t, ExecWithin w (useWorkspace game) s t (H+4*roundRegs.length) ∧ live i t ∧
      t.regs 22 = .inl r ∧ Q t.mem ∧
      ∀ j, j < low ∨ endAt ≤ j → t.mem j = s.mem j := by
  obtain ⟨t,go,fr,addr,⟨u,hq,rest⟩,keep⟩ :=
    h.protectState lt ptr lo hi room (fun d => Q d.mem) run
  exact ⟨t,go,fr,addr,by rwa [rest.mem_eq],keep⟩

theorem RoundFrame.protect (h : live i s) (lt : i ≤ T)
    (ptr : s.regs 22 = .inl r) (lo : l.mask ≤ r) (room : r+roundRegs.length ≤ endAt)
    (Q : (ℕ → ℕ ⊕ ℝ) → Prop)
    (run : ∀ d, live i d → d.regs 22 = .inl (r+roundRegs.length) →
      Frame (M := real) {22} (Set.Ico r (r+roundRegs.length)) s d →
      ∃ u, ExecWithin w game d u H ∧
        (∀ j ∈ ([0,1,22] : List Reg), u.regs j = d.regs j) ∧
        (∀ j, j < r+roundRegs.length ∨ endAt ≤ j → u.mem j = d.mem j) ∧ Q u.mem) :
    ∃ t, ExecWithin w (useWorkspace game) s t (H+4*roundRegs.length) ∧ live i t ∧
      t.regs 22 = .inl r ∧ Q t.mem ∧
      ∀ j, j < r ∨ endAt ≤ j → t.mem j = s.mem j := by
  apply h.protectFrom lt ptr lo le_rfl room Q
  intro d ready addr push
  obtain ⟨u,go,keep,mem,out⟩ := run d ready addr push
  exact ⟨u,go,keep,fun j hj => mem j (by omega),out⟩

end GraphAlgorithms.Congestion.Network.Traversal

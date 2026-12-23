import Algorithms.Graph.FairFlow.RoundWorkspace

/-! Reuse the retired layer history for the trim. The callee receives
the beginning of this storage in register 22 after the live registers. -/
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

def Layout.supply (l : Layout n) := l.limit+roundRegs.length

theorem Call.supply_le (h : Call G order q a w endAt ps l x s) :
    l.supply ≤ bound (top+N+N) N b+roundRegs.length :=
  Nat.add_le_add_right h.limit_le _

def trimWorkspace (body : Block) : Block :=
  .seq (.op (.alu .wordAdd 22 ![18,3])) (useWorkspace body)

theorem RoundFrame.withTrimFrom {low : ℕ} (lo : l.mask ≤ low) (hi : low ≤ l.limit)
    (h : live T s) (space : l.supply ≤ endAt)
    (Q : (ℕ → ℕ ⊕ ℝ) → Prop)
    (run : ∀ d, live T d → d.regs 22 = .inl l.supply →
      (∀ j, j < l.limit ∨ l.supply ≤ j → d.mem j = s.mem j) →
      ∃ u, ExecWithin w game d u H ∧
        (∀ j ∈ ([0,1,22] : List Reg), u.regs j = d.regs j) ∧
        (∀ j, j < low ∨ (l.limit ≤ j ∧ j < l.supply) ∨ endAt ≤ j → u.mem j = d.mem j) ∧ Q u.mem) :
    ∃ t, ExecWithin w (trimWorkspace game) s t (H+61) ∧ live T t ∧ Q t.mem ∧
      ∀ j, j < low ∨ endAt ≤ j → t.mem j = s.mem j := by
  have le := h.toCall.bounds.2.2.2.bounds
  have add := exec_wordAdd (dst := 22) h.active.data.tmp h.size (h.toCall.bounds.2.2.2 : l.limit < 2^w)
  let v := s.set 22 (.inl l.limit)
  have frame : live T v := h.recover add.within rfl (by rfl) (fun _ _ => rfl)
  obtain ⟨t,go,ready,_,out,keep⟩ := frame.protectFrom (game := game)
    (H := H) le_rfl (r := l.limit) rfl lo hi space Q (by
      intro d f ptr push
      exact run d f ptr (fun j hj => push.mem j (by unfold Layout.supply at hj; simp; omega)))
  exact ⟨t,(add.within.seq go).mono (by rw [show roundRegs.length = 15 by rfl]; omega),
    ready,out,keep⟩

theorem RoundFrame.withTrim (h : live T s) (space : l.supply ≤ endAt)
    (Q : (ℕ → ℕ ⊕ ℝ) → Prop)
    (run : ∀ d, live T d → d.regs 22 = .inl l.supply →
      (∀ j, j < l.limit ∨ l.supply ≤ j → d.mem j = s.mem j) →
      ∃ u, ExecWithin w game d u H ∧
        (∀ j ∈ ([0,1,22] : List Reg), u.regs j = d.regs j) ∧
        (∀ j, j < l.supply ∨ endAt ≤ j → u.mem j = d.mem j) ∧ Q u.mem) :
    ∃ t, ExecWithin w (trimWorkspace game) s t (H+61) ∧ live T t ∧ Q t.mem ∧
      ∀ j, j < l.limit ∨ endAt ≤ j → t.mem j = s.mem j := by
  have le := h.toCall.bounds.2.2.2.bounds
  apply h.withTrimFrom (by omega) le_rfl space Q
  intro d fr ptr same
  obtain ⟨u,go,regs,keep,out⟩ := run d fr ptr same
  exact ⟨u,go,regs,fun j hj => keep j (by unfold Layout.supply at *; omega),out⟩

end GraphAlgorithms.Congestion.Network.Traversal

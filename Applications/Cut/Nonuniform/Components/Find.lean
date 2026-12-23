import Applications.Cut.Nonuniform.Components.Test

/-! The remaining count determines the next seed. Reaching zero can mean
either a successful early exit or exhaustion of all seeds. -/
namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic SC.Component
open MatrixAlgorithms.Dense

variable {n w r : ℕ} {s d : State} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)}

def inspect : Block :=
  .seq (.op (.alu .wordSub 20 ![2,22])) (.seq weigh check)

def search : Block :=
  .seq (.op (.copy 22 2)) <| .seq (.op (.const 23 (.rational 0)))
    (.loop (belowLength 0 22) inspect)

def selected (C D : Fin n → Fin n → ℚ) : Finset (Fin n) := (freeCut C D).getD ∅

private structure SearchInv (w r : ℕ) (C D : Fin n → Fin n → ℚ) (j : ℕ) (b : State) : Prop where
  live : Layout b w r C D
  idx : b.regs 22 = .inl j
  le : j ≤ n
  status : (j = 0 ∧ Winner b w C D (selected C D)) ∨
    (b.regs 23 = .inr 0 ∧ ∀ y : Fin n, y.val < n-j → y ∉ freeSeeds C D)

private theorem inspect_spec {i : ℕ} (inv : SearchInv w r C D (i+1) s) :
    ∃ j d, ExecWithin w inspect s d (1+(weighCost n+7)) ∧ SearchInv w r C D j d ∧ j < i+1 := by
  have h := inv.live
  have le := inv.le
  have room := h.room
  obtain ⟨empty,no⟩ := inv.status.resolve_left (by omega)
  let x : Fin n := ⟨n-(i+1),by omega⟩
  have seed := exec_wordSub (dst := 20) h.size inv.idx (show n < 2^w by omega) le
  have live := h.keep seed.within (by decide) (fun _ _ => rfl)
  obtain ⟨a,first,data,arr,ca,da⟩ := weigh_spec x live rfl
  obtain ⟨d,j,run,ptr,less,next⟩ := check_spec x data arr ca da
    ((Frame.saved first 22 (by decide)).trans inv.idx) (by omega)
    ((Frame.saved first 23 (by decide)).trans empty)
  have fr := Frame.scratch run {22,23,24,25,26} (by decide)
  refine ⟨j,d,seed.within.seq (first.seq run),
    ⟨data.keep run (by decide) (fun i _ => congrFun fr.mem_eq i),ptr,by omega,?_⟩,less⟩
  rcases next with ⟨stop,yes,win⟩|⟨eqj,bad,flag⟩
  · rw [selected,free_first x yes no]
    exact .inl ⟨stop,win⟩
  subst j
  right
  refine ⟨flag,fun y hy => ?_⟩
  by_cases old : y.val < n-(i+1)
  · exact no _ old
  have eq : y = x := Fin.ext (by dsimp [x]; omega)
  exact eq.symm ▸ bad

def searchCost (n : ℕ) := 1+(1+(n*(1+(weighCost n+7)+2)+2))

theorem search_spec (h : Layout s w r C D) :
    ∃ d, ExecWithin w search s d (searchCost n) ∧ Layout d w r C D ∧
      Winner d w C D (selected C D) := by
  have fit : n < 2^w := by have := h.room; omega
  have init := exec_copy (dst := 22) h.size fit
  have live := h.keep init.within (by decide) (fun _ _ => rfl)
  have flag := exec_zero (w := w) (dst := 23) (s := s.set 22 (.inl n))
  have start : SearchInv w r C D n ((s.set 22 (.inl n)).set 23 (.inr 0)) :=
    ⟨live.keep flag.within (by decide) (fun _ _ => rfl),rfl,le_rfl,.inr ⟨rfl,by simp⟩⟩
  obtain ⟨j,d,run,inv,stop⟩ := descend (body := inspect) (b := 1+(weighCost n+7))
    0 22 (show 0 < 2^w by omega) id (SearchInv w r C D)
    (fun _ _ a => ⟨a.live.base,a.idx,a.le.trans_lt fit⟩) start (by
      rintro (_|i) b hb pos
      · omega
      exact inspect_spec hb)
  refine ⟨d,init.within.seq (flag.within.seq run),inv.live,?_⟩
  rcases inv.status with ⟨_,win⟩|⟨empty,no⟩
  · exact win
  have none : ¬ (freeSeeds C D).Nonempty := fun ⟨x,hx⟩ => no x (by omega) hx
  rw [selected,freeCut,dite_eq_right none]
  exact .empty empty

end SC.Scores.Component

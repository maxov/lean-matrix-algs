import Applications.Cut.Nonuniform.Components.Build

/-! Stop at the first qualifying seed. The zero test on capacity is exact,
including for inputs with signed entries. -/
namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic SC.Component
open MatrixAlgorithms.Dense

variable {n w r : ℕ} {s d : State} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)}

def accept : Block :=
  .seq (.op (.const 22 (.word 0))) <| .seq (.op (.const 23 (.rational 1))) <|
  .seq (.op (.const 24 (.rational 0))) <| .seq (.op (.const 25 (.rational 0))) (.op (.copy 26 4))

def advance : Block := .op (.alu .wordSub 22 ![22,1])

def check : Block :=
  .branch (.test .lt ![8,15]) (.branch (.test .eq ![8,14]) accept advance) advance

theorem accept_spec (h : Layout s w r C D) (a : ArrayAt s w r (indicator S))
    (pos : 0 < rationalCutCost D S) (free : rationalCutCost C S = 0) :
    ∃ d, Exec w accept s d 5 ∧ d.regs 22 = .inl 0 ∧ Winner d w C D S := by
  have room := h.room
  refine ⟨_,thenDo 4 (exec_word (Nat.two_pow_pos w)) <| thenDo 3 exec_one <|
    thenDo 2 exec_zero <| thenDo 1 exec_zero (exec_copy (by exact h.ptr) (by omega)),
    rfl,.found (t := 0) (r := r) (f := indicator S) rfl ?_ rfl rfl (a.keep rfl)
      (above S).symm pos⟩
  simp [Data.set,free]

theorem check_spec {i : ℕ} (x : Fin n) (h : Layout s w r C D)
    (a : ArrayAt s w r (indicator (capacityComponent C x)))
    (ca : s.regs 14 = .inr (rationalCutCost C (capacityComponent C x)))
    (da : s.regs 15 = .inr (rationalCutCost D (capacityComponent C x)))
    (atIndex : s.regs 22 = .inl (i+1)) (fit : i+1 < 2^w) (flag : s.regs 23 = .inr 0) :
    ∃ d j, ExecWithin w check s d 7 ∧ d.regs 22 = .inl j ∧ j < i+1 ∧
      ((j = 0 ∧ x ∈ freeSeeds C D ∧ Winner d w C D (capacityComponent C x)) ∨
        (j = i ∧ x ∉ freeSeeds C D ∧ d.regs 23 = .inr 0)) := by
  have pos := lt_eval w h.zero da
  have eq : (Cond.test (M := Q) .eq ![8,14]).eval w s =
      some (decide (0 = rationalCutCost C (capacityComponent C x))) := by
    simp [Cond.eval,admissible,evalTest,Fin.forall_fin_two,h.zero,ca]
  have dec := exec_wordSub (dst := 22) atIndex h.one fit (by omega)
  by_cases hp : 0 < rationalCutCost D (capacityComponent C x)
  · rw [decide_eq_true hp] at pos
    by_cases hc : 0 = rationalCutCost C (capacityComponent C x)
    · obtain ⟨d,put,stop,ok⟩ := accept_spec h a hp hc.symm
      exact ⟨d,0,⟨7,le_rfl,.branch_pos pos (.branch_pos (eq.trans (by simp [hc])) put)⟩,
        stop,by omega,.inl ⟨rfl,by simp [freeSeeds,hp,hc.symm],ok⟩⟩
    exact ⟨_,i,⟨4,by decide,.branch_pos pos (.branch_neg (eq.trans (by simp [hc])) dec)⟩,
      rfl,by omega,.inr ⟨rfl,by simp [freeSeeds,Ne.symm hc],flag⟩⟩
  exact ⟨_,i,⟨3,by decide,.branch_neg (pos.trans (by simp [hp])) dec⟩,rfl,by omega,
    .inr ⟨rfl,by simp [freeSeeds,hp],flag⟩⟩

theorem free_first (x : Fin n) (yes : x ∈ freeSeeds C D)
    (no : ∀ y : Fin n, y.val < x.val → y ∉ freeSeeds C D) :
    freeCut C D = some (capacityComponent C x) := by
  have ne : (freeSeeds C D).Nonempty := ⟨x,yes⟩
  have eq := le_antisymm ((freeSeeds C D).min'_le x yes)
    (le_of_not_gt (fun lt => no _ lt ((freeSeeds C D).min'_mem ne)))
  rw [freeCut,dite_eq_left ne,eq]

end SC.Scores.Component

import Applications.Cut.Nonuniform.Gram.Table
import Applications.Cut.Nonuniform.Reduction.Theory.Algorithm

/-! Both projections and squared distances sum down the coordinate
rows of the transposed Gram factor. The row kernel cannot modify the
output index, accumulator, or memory. -/
namespace SC.Project
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w p q r i t : ℕ} {s a b : Scores.State} {v : Fin n → Fin m → ℚ}
    {e : Fin m → Bool} {x y : Fin n}

def total (term : Block) : Block :=
  .seq (.op (.const 18 (.rational 0))) <| .seq (.op (.const 19 (.word 0))) <|
  .loop (belowLength 19 3) <| .seq term <| .seq (.op (.alu .add 18 ![18,20]))
    (.op (.alu .wordAdd 19 ![19,1]))

def partialSum (f : Fin m → ℚ) (j : ℕ) :=
  ∑ k ∈ Finset.range j, if h : k < m then f ⟨k,h⟩ else 0

abbrev Work := ({18,19,20,21,22,23,24,25,26,27} : Set (Fin 28))
abbrev Temp := ({20,21,22,23,24,25,26,27} : Set (Fin 28))

theorem total_spec {term : Block} (f : Fin m → ℚ)
    (one : s.regs 1 = .inl 1) (len : s.regs 3 = .inl m) (fit : m < 2^w)
    (eval : ∀ (u : Fin m) a, Frame Work ∅ s a → a.regs 19 = .inl u.val →
      ∃ b, Exec w term a b t ∧ b.regs 20 = .inr (f u) ∧ Frame Temp ∅ a b) :
    ∃ a, Exec w (total term) s a (1+(1+(m*(t+2+2)+2))) ∧
      a.regs 18 = .inr (∑ j, f j) ∧ Frame Work ∅ s a := by
  let I (i : ℕ) (a : Scores.State) := Frame Work ∅ s a ∧
    a.regs 18 = .inr (partialSum f i) ∧ a.regs 19 = .inl i
  let step : Block := .seq term <| .seq (.op (.alu .add 18 ![18,20]))
    (.op (.alu .wordAdd 19 ![19,1]))
  let b := (s.set 18 (.inr 0)).set 19 (.inl 0)
  have init : I 0 b := by
    refine ⟨⟨?_,fun _ _ => rfl⟩,by simp [b,Data.set,partialSum],rfl⟩
    intro i hi
    simp only [Work,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hi
    simp [b,Data.set,hi.1,hi.2.1]
  have go (i) (a) (h : I i a) (hi : i < m) :
      ∃ b, Exec w step a b (t+2) ∧ I (i+1) b := by
    obtain ⟨c,run,val,g⟩ := eval ⟨i,hi⟩ a h.1 h.2.2
    have fr := h.1.trans (g.mono (by intro i h; exact Or.inr (Or.inr h)) (fun _ h => h))
    have add := exec_add (dst := 18) (w := w) ((g.reg 18 (by decide)).trans h.2.1) val
    have idx := (g.reg 19 (by decide)).trans h.2.2
    have inc := (fr.reg 1 (by decide)).trans one
    refine ⟨_,run.seq (add.seq (exec_wordAdd (u := i) (v := 1)
      (by exact idx) (by exact inc) (by omega))),⟨?_,fr.mem⟩,?_,rfl⟩
    · intro j hj
      have l := fr.reg j hj
      simp only [Work,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hj
      simp [Data.set,hj.1,hj.2.1,l]
    · simp [Data.set,partialSum,Finset.sum_range_succ,hi]
  obtain ⟨a,loop,out⟩ := scanExact 19 3 fit I
    (fun _ _ h => ⟨h.2.2,(h.1.reg 3 (by decide)).trans len⟩) init go
  refine ⟨_,exec_zero.seq ((exec_word (Nat.two_pow_pos w)).seq loop),?_,out.1⟩
  simpa [partialSum,← Fin.sum_univ_eq_sum_range] using out.2.1

end SC.Project

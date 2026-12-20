import CslibFrontier.Computability.GenericRAM.Algebraic.Structured
import Mathlib.Data.List.OfFn

/-!
Reusable certificates on Frontier's exact real machine. A caller supplies an
ordinary function, its input encoding, and a loop invariant. The program is
fixed before the operand, word width, and input-fit proof are introduced.
-/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

namespace Scan
abbrev D := Data real 12
abbrev Block := Code real 12
abbrev Cells := List (ℕ ⊕ ℝ)

def initial (l : Cells) : D := (State.initList (M := real) (r := 12) (.inl 0) l).data

theorem cell {l : Cells} {i : ℕ} {v : ℕ ⊕ ℝ} (h : l[i]? = some v) :
    (initial l).mem i = v := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
  exact (State.initList_mem_getElem (M := real) (r := 12) (.inl 0) l rfl hi).trans e

/-- Registers 0–4 hold zero, length, index, one and accumulator. -/
def test : Cond real 12 := .test .wordLt ![2,1]

structure Header (m i : ℕ) (d : D) : Prop where
  le : i ≤ m
  zero : d.regs 0 = .inl 0
  len : d.regs 1 = .inl m
  idx : d.regs 2 = .inl i
  one : d.regs 3 = .inl 1

def program (setup body : Block) : Block :=
  .seq setup (.seq (.loop test body) (.op (.store 0 4)))

/-- Count every load, local operation, loop edge, output write and halt. -/
theorem run {l : Cells} {w m a b : ℕ} {setup body : Block}
    (pc : (program setup body).size < 2^w) (len : m < 2^w)
    (I : ℕ → D → Prop) (header : ∀ i d, I i d → Header m i d)
    (start : ∃ d, Exec w setup (initial l) d a ∧ I 0 d)
    (next : ∀ i d, I i d → i < m → ∃ e, Exec w body d e b ∧ I (i+1) e)
    {z : ℝ} (done : ∀ d, I m d → d.regs 4 = .inr z) :
    ∃ t, ExecutesSlice (M := real) w ((program setup body).program 0)
      (State.initList (.inl 0) l) (encReal.encode z) t ∧ t ≤ a + m*(b+2) + 4 := by
  have guard (i d) (h : I i d) : test.eval w d = some (decide (i < m)) := by
    have H := header i d h
    have hi := H.le.trans_lt len
    simp [test, Cond.eval, admissible, evalTest, Fin.forall_fin_two, H.idx, H.len, hi, len]
  obtain ⟨x,hx,h⟩ := start
  obtain ⟨j,y,⟨t,ht,loop⟩,hy,stop⟩ :=
    Cslib.Program.ExecWithin.loop_invariant_state (I := instructionSet (M := real) w 12)
      (t := test) (body := body) (T := b) I (fun i => m-i)
      (by
        intro i d hd hg
        change test.eval w d = some true at hg
        have hi : i < m := by simpa only [guard i d hd,Option.some.injEq,decide_eq_true_eq] using hg
        obtain ⟨e,he,inv⟩ := next i d hd hi
        exact ⟨i+1,e,he.within,inv,by omega⟩) h
      (by
        intro i d hd hg
        change ¬test.eval w d = some true at hg
        change test.eval w d = some false
        rw [guard i d hd] at hg ⊢
        simpa using hg)
  change test.eval w y = some false at stop
  have hj : ¬j < m := by simpa only [guard j y hy,Option.some.injEq,decide_eq_false_iff_not] using stop
  have ej := (header j y hy).le.antisymm (Nat.le_of_not_gt hj)
  subst j
  have hz := done y hy
  have h0 := (header m y hy).zero
  have last : Exec (M := real) w (.op (.store 0 4)) y (y.write 0 (.inr z)) 1 := by
    simpa only [hz] using (Exec.store (k := w) (x := y) (addr := 0) (src := 4) (a := 0)
      (by simp [real,model,address,h0]) (by simp [real,model,admissible,hz]))
  have path : Exec w (program setup body) (initial l) _ _ := hx.seq (loop.seq last)
  refine ⟨_, executesSlice_program (out := encReal.encode z) path 0 pc h0
    (Nat.two_pow_pos _) ?_ ?_ ?_, ?_⟩
  · change 1 ≤ 2^w; exact Nat.two_pow_pos _
  · rw [encField_encode,outputsSlice_cons]
    exact ⟨by simp [Data.write], by simp [OutputsSlice]⟩
  · simp [encField_encode,admissible]
  · simp only [Nat.sub_zero] at ht
    omega

end Scan
end
end MatrixAlgorithms

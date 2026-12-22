import Algorithms.Discrepancy.Gaussian.Sampling.Work
import Algorithms.Matrix.RowMajor.Backfill
import Algorithms.Machine.Algebraic.Transfer

/-! Consecutive powers for a row of the Vandermonde matrix.
The recurrence starts at one even for the zero grid point. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
open Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def next : Prog :=
  .seq (storeAt 8 10 9 3) <| .seq (.op (.alu .mul 8 ![8,6])) (.op (.alu .wordAdd 3 ![3,35]))

def row : Prog :=
  .seq (.op (.alu .toField 6 ![5])) <| .seq (.op (.const 3 (.word 0))) <|
  .seq (.op (.const 8 (.rational 1))) (.loop (belowLength 3 33) next)

def rowCost (m : ℕ) := 1+(1+(1+(m*(4+2)+2)))

structure Powers (s : X) (p i j : ℕ) (t : X) : Prop where
  idx : t.regs 3 = .inl j
  point : t.regs 6 = .inr (i:ℚ)
  value : t.regs 8 = .inr ((i:ℚ)^j)
  keep : ∀ l : Fin 48, l = 5 ∨ l = 9 ∨ 32 ≤ l → t.regs l = s.regs l
  cells : ∀ k, k < j → t.mem (p+k) = .inr ((i:ℚ)^k)
  rest : UnchangedOutside s t p j

theorem row_spec (idx : s.regs 5 = .inl i) (ptr : s.regs 9 = .inl p)
    (one : s.regs 35 = .inl 1) (len : s.regs 33 = .inl m) (hi : i < m) (fit : p+m < 2^w) :
    ∃ t, Exec w row s t (rowCost m) ∧ Powers s p i m t := by
  let a := ((s.set 6 (.inr i)).set 3 (.inl 0)).set 8 (.inr 1)
  have start : Powers s p i 0 a := by
    refine ⟨rfl,rfl,by rw [pow_zero]; rfl,?_,fun _ hk => False.elim (by omega),fun _ _ => rfl⟩
    intro l hl
    simp [a,Data.set,show l ≠ 8 by omega,show l ≠ 3 by omega,show l ≠ 6 by omega]
  have step (j : ℕ) (t : X) (h : Powers s p i j t) (hj : j < m) :
      ∃ u, Exec w next t u 4 ∧ Powers s p i (j+1) u := by
    have put := exec_storeFieldAt (w := w) (tmp := 10) ((h.keep 9 (by decide)).trans ptr)
      h.idx (by omega) (by decide) h.value
    let b := (t.set 10 (.inl (p+j))).write (p+j) (.inr ((i:ℚ)^j))
    let u := (b.set 8 (.inr ((i:ℚ)^j*i))).set 3 (.inl (j+1))
    have run : Exec w next t u 4 :=
      thenDo 2 put <| thenDo 1 (exec_mul (x := (i:ℚ)^j) (y := (i:ℚ))
        (by exact h.value) (by exact h.point))
        (exec_wordAdd (u := j) (v := 1) (by exact h.idx)
          (by exact (h.keep 35 (by decide)).trans one) (by omega))
    refine ⟨_,run,rfl,h.point,by rw [pow_succ]; rfl,?_,?_,?_⟩
    · intro l hl
      exact (Frame.saved run.within l (by
        simp [next,storeAt,Frame.destination]; omega)).trans (h.keep _ hl)
    · intro k hk
      by_cases e : k = j
      · subst k; exact Function.update_self ..
      exact (Function.update_of_ne (by omega : p+k ≠ p+j) _ _).trans (h.cells _ (by omega))
    · exact fun k hk => (Function.update_of_ne (by omega : k ≠ p+j) _ _).trans (h.rest _ (by omega))
  obtain ⟨t,run,z⟩ := scanExact 3 33 (by omega : m < 2^w) (fun j => Powers s p i j)
    (fun _ _ g => ⟨g.idx,(g.keep _ (by decide)).trans len⟩) start step
  exact ⟨_,(exec_toField idx (by omega)).seq <|
    (exec_word (Nat.two_pow_pos w)).seq (exec_one.seq run),z⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation

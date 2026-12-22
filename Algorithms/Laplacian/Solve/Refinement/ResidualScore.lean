import Algorithms.Laplacian.Solve.Refinement.SparseQuery
import Algorithms.Matrix.Vector.Dot

/-! A single pass evaluates the squared distance. Write the Boolean verdict
right after the candidate vector, reusing the product buffer. -/
namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {s t : D} {w n p q u : ℕ} {τ : ℝ} {a : Problem}

def squared : Block :=
  .seq (.op (.alu .sub 8 ![8,9])) (.op (.alu .mul 8 ![8,8]))

theorem squared_spec : Binary squared (fun x y => (x-y)*(x-y)) 2 := by
  refine ⟨rfl,?_⟩
  intro w d x y hx hy
  exact ⟨_,thenDo 1 (exec_sub hx hy) (exec_mul (x := x-y) (y := x-y) rfl rfl),rfl,
    (Frame.set ..).mono (by simp) le_rfl |>.trans ((Frame.set ..).mono (by simp) le_rfl)⟩

def flag : Block :=
  .seq (.op (.alu .mul 18 ![18,18])) <|
  .seq (.branch (.test .lt ![18,11]) (.op (.const 8 (.word 0))) (.op (.const 8 (.word 1))))
    (.op (.store 4 8))

theorem flag_spec {r : ℝ} (target : s.regs 18 = .inr τ) (score : s.regs 11 = .inr r)
    (dst : s.regs 4 = .inl p) (fit : p < 2^w) (wide : 1 < 2^w) :
    ∃ t, ExecWithin w flag s t 5 ∧ t.mem p = .inl (decide (r ≤ τ*τ)).toNat ∧
      t.regs 17 = s.regs 17 ∧ ∀ j, j ≠ p → t.mem j = s.mem j := by
  let d := s.set 18 (.inr (τ*τ))
  let b := decide (r ≤ τ*τ)
  let u := d.set 8 (.inl b.toNat)
  have mul : Exec (M := real) w (.op (.alu .mul 18 ![18,18])) s d 1 := exec_mul target target
  have cmp := lt_eval w (rfl : d.regs 18 = .inr (τ*τ)) (show d.regs 11 = .inr r from score)
  have test : ExecWithin w (.branch (.test .lt ![18,11]) (.op (.const 8 (.word 0)))
      (.op (.const 8 (.word 1))) : Block) d u 3 := by
    by_cases ok : r ≤ τ*τ
    · simp only [u,b,decide_eq_true ok,Bool.toNat_true]
      exact ⟨3,le_rfl,.branch_neg (cmp.trans (by simp [not_lt.mpr ok])) (exec_word wide)⟩
    simp only [u,b,decide_eq_false ok,Bool.toNat_false]
    exact ⟨2,by decide,.branch_pos (cmp.trans (by simp [lt_of_not_ge ok])) (exec_word (Nat.two_pow_pos w))⟩
  have ok : b.toNat < 2^w := by cases b <;> simp [wide]
  have put := Exec.store (k := w) (x := u) (addr := 4) (src := 8) (a := p)
    (by simp [address,show u.regs 4 = .inl p from dst,fit])
    (by exact decide_eq_true ok)
  exact ⟨_,mul.within.seq (test.seq put.within),Function.update_self _ _ _,rfl,
    fun _ hi => Function.update_of_ne hi _ _⟩

def residualScore : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 16)) <| .seq (.op (.copy 5 15))
    (.seq (reduce (.seq (pair 4) squared)) flag)

def distance (x y : Vec n) := ∑ i, (x i-y i)*(x i-y i)

theorem residualScore_spec {x y : Vec n} (one : s.regs 1 = .inl 1) (dim : s.regs 14 = .inl n)
    (prod : s.regs 16 = .inl p) (rhs : s.regs 15 = .inl q) (target : s.regs 18 = .inr τ)
    (hx : Holds s p x) (hy : Holds s q y) (earlier : q+n ≤ p) (fit : p+n < 2^w)
    (wide : 1 < 2^w) :
    ∃ t, ExecWithin w residualScore s t (12+10*n) ∧
      t.mem p = .inl (decide (distance x y ≤ τ*τ)).toNat ∧
      t.regs 17 = s.regs 17 ∧ ∀ j, j ≠ p → t.mem j = s.mem j := by
  let d := ((s.set 2 (.inl n)).set 4 (.inl p)).set 5 (.inl q)
  obtain ⟨u,run,score,k,mem⟩ := reducePair_spec (s := d) (p := p) (q := q)
    squared_spec ⟨one,rfl⟩ rfl rfl (by omega : n < 2^w) fit.le (by omega) hx hy
  obtain ⟨t,last,out,ret,old⟩ := flag_spec ((k 18 (by decide)).trans target)
    score ((k 4 (by decide)).trans (rfl : d.regs 4 = .inl p)) (by omega : p < 2^w) wide
  rw [show 12+10*n = 1+(1+(1+((1+(1+(n*(4+2+4)+2)))+5))) by omega]
  refine ⟨_,(exec_copy dim (by omega : n < 2^w)).within.seq
    ((exec_copy (n := p) (by exact prod) (by omega)).within.seq
    ((exec_copy (n := q) (by exact rhs) (by omega)).within.seq (run.seq last))),
    out,ret.trans ((k 17 (by decide)).trans rfl),fun j hj => (old j hj).trans (congrFun mem j)⟩

end
end GraphAlgorithms.Refinement

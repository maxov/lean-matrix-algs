import Algorithms.Solvers.BoxSimplex.Theory.Arithmetic
import Computation.Algebraic.Formula.Map
import Computation.Algebraic.Scan
import Computation.Memory.Scratch

/-! In-place exponential factors on the algebraic RAM. One scan halves
the argument, the next squares the shifted result. Both use the same
precision word. The field values need no word conversions. -/
noncomputable section
namespace RAMLib.BoxSimplex.Factor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {n w i : ℕ} {x : ℝ} {s : Data real 10}

private def init : Code real 10 :=
  .seq (.op (.const 2 (.word 0))) <|
  .seq (.op (.const 3 (.word 1))) <|
  .seq (.op (.const 4 (.rational (1/2)))) (.op (.const 5 (.rational 1)))

private def shift : Code real 10 :=
  .seq (.op (.alu .add 0 ![5,0])) (.op (.const 2 (.word 0)))

private def body (src : Fin 10) : Code real 10 :=
  .seq (.op (.alu .mul 0 ![0,src])) (.op (.alu .wordAdd 2 ![2,3]))

private structure Phase (n : ℕ) (f : ℕ → ℝ) (i : ℕ) (s : Data real 10) : Prop where
  arg : s.regs 0 = .inr (f i)
  len : s.regs 1 = .inl n
  idx : s.regs 2 = .inl i
  one : s.regs 3 = .inl 1
  half : s.regs 4 = .inr (1/2)
  unit : s.regs 5 = .inr 1

private theorem pass {f : ℕ → ℝ} (src : Fin 10) (fit : n < 2^w) (h : Phase n f 0 s)
    (next : ∀ i d, Phase n f i d → ∃ y, d.regs src = .inr y ∧ f i * y = f (i+1)) :
    ∃ t, Exec w (.loop (belowLength 2 1) (body src)) s t (n*(2+2)+2) ∧ Phase n f n t := by
  apply scanExact 2 1 fit (Phase n f) (fun _ _ g => ⟨g.idx,g.len⟩) h
  intro i d p lt
  obtain ⟨y,hy,eq⟩ := next i d p
  let a := d.set 0 (.inr (f i * y))
  have inc := exec_wordAdd (x := a) (dst := 2) (a := 2) (b := 3)
    (u := i) (v := 1) p.idx p.one (Nat.lt_of_le_of_lt lt fit)
  exact ⟨_,(exec_mul p.arg hy).seq inc,⟨by rw [← eq]; rfl,p.len,rfl,p.one,p.half,p.unit⟩⟩

def unary : Formula.Unary where
  eval := factor
  cost n := 4+(n*(2+2)+2)+2+(n*(2+2)+2)
  code := .seq (.seq (.seq init (.loop (belowLength 2 1) (body 4))) shift)
    (.loop (belowLength 2 1) (body 0))
  spec := by
    intro w n x s arg len wide fit
    let f := fun i : ℕ => x / 2^i
    let g := fun i : ℕ => (fun y : ℝ => y*y)^[i] (1+x/2^n)
    have start : ∃ t, Exec w init s t 4 ∧ Phase n f 0 t := by
      refine ⟨_,thenDo 3 (exec_word (Nat.two_pow_pos w)) <| thenDo 2 (exec_word wide) <|
        thenDo 1 (exec_rational w (1/2)) exec_one,
        ⟨by simp only [f,pow_zero,div_one]; exact arg,len,rfl,rfl,?_,rfl⟩⟩
      norm_num [Data.set]
    obtain ⟨u,initRun,st⟩ := start
    obtain ⟨v,h,a⟩ := pass 4 fit st (fun i d p =>
      ⟨_,p.half,by simp only [f,pow_succ,← div_div]; ring⟩)
    have mid : ∃ t, Exec w shift v t 2 ∧ Phase n g 0 t :=
      ⟨_,(exec_add a.unit a.arg).seq (exec_word (Nat.two_pow_pos w)),
        ⟨rfl,a.len,rfl,a.one,a.half,a.unit⟩⟩
    obtain ⟨r,k,b⟩ := mid
    obtain ⟨t,e,c⟩ := pass 0 fit b (fun i d p =>
      ⟨_,p.arg,by rw [show g (i+1) = g i * g i from Function.iterate_succ_apply' ..]⟩)
    have run := ((initRun.seq h).seq k).seq e
    exact ⟨_,run,c.arg,c.len,(Frame.scratch run.within Set.univ rfl).mem_eq⟩

theorem map_spec {m p : ℕ} {s : Data real 15}
    (lim : s.regs 1 = .inl m) (len : s.regs 11 = .inl n) (one : s.regs 12 = .inl 1)
    (base : s.regs 13 = .inl p) (wide : 1 < 2^w) (terms : m < 2^w)
    (fit : n < 2^w) (room : p+n ≤ 2^w)
    (v : Fin n → ℝ) (input : ∀ j, s.mem (p+j.val) = .inr (v j)) :
    ∃ t, Exec w unary.map s t (n*(8*m+17)+3) ∧ WritesIn w unary.map s (Set.Ico p (p+n)) ∧
      (∀ j, t.mem (p+j.val) = .inr (factor m (v j))) ∧
      (∀ i, Formula.Unary.keep i → t.regs i = s.regs i) ∧
      (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  rw [show n*(8*m+17)+3 = unary.mapCost m n by simp only [Formula.Unary.mapCost,unary]; ring]
  exact Formula.Unary.map_spec (f := unary) rfl lim len one base wide terms fit room v input

end RAMLib.BoxSimplex.Factor

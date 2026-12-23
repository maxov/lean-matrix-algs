import Algorithms.Solvers.BoxSimplex.Theory.Arithmetic
import Computation.Algebraic.Formula.Map
import Computation.Memory.Scratch

/-! In-place exponential factors on the algebraic RAM. One scan halves
the argument, the next squares the shifted result. Both use the same
field parameter, so arbitrary precision counts fit any word width. -/
noncomputable section
namespace RAMLib.BoxSimplex.Factor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {n w i : ℕ} {x : ℝ} {s : Data real 10}

private def init : Code real 10 :=
  .seq (.op (.const 2 (.rational 0))) <|
  .seq (.op (.const 3 (.rational 1))) <|
  .seq (.op (.const 4 (.rational (1/2)))) (.op (.const 5 (.rational 1)))

private def shift : Code real 10 :=
  .seq (.op (.alu .add 0 ![5,0])) (.op (.const 2 (.rational 0)))

private def body (src : Fin 10) : Code real 10 :=
  .seq (.op (.alu .mul 0 ![0,src])) (.op (.alu .add 2 ![2,3]))

private structure Phase (n : ℕ) (f : ℕ → ℝ) (i : ℕ) (s : Data real 10) : Prop where
  arg : s.regs 0 = .inr (f i)
  len : s.regs 1 = .inr n
  idx : s.regs 2 = .inr i
  one : s.regs 3 = .inr 1
  half : s.regs 4 = .inr (1/2)
  unit : s.regs 5 = .inr 1

private def loop (src : Fin 10) : Code real 10 := .loop (.test .lt ![2,1]) (body src)

private theorem pass {f : ℕ → ℝ} (src : Fin 10) (h : Phase n f 0 s)
    (next : ∀ i d, Phase n f i d → ∃ y, d.regs src = .inr y ∧ f i * y = f (i+1)) :
    ∃ t, Exec w (loop src) s t (n*(2+2)+2) ∧ Phase n f n t := by
  suffices ∀ i j, i+j = n → ∀ d, Phase n f i d →
      ∃ t, Exec w (loop src) d t (j*(2+2)+2) ∧ Phase n f n t from
    this 0 n (Nat.zero_add _) s h
  intro i j
  induction j generalizing i with
  | zero =>
    intro he d hd
    rw [Nat.add_zero] at he
    subst i
    exact ⟨d,.loop_exit ((lt_eval w hd.idx hd.len).trans (by simp)),hd⟩
  | succ j ih =>
    intro he d p
    obtain ⟨y,hy,eq⟩ := next i d p
    let a := d.set 0 (.inr (f i * y))
    have inc := exec_add (w := w) (s := a) (dst := 2) (a := 2) (b := 3)
      (x := (i : ℝ)) (y := 1) p.idx p.one
    have step : Phase n f (i+1) (a.set 2 (.inr ((i : ℝ)+1))) :=
      ⟨by rw [← eq]; rfl,p.len,by rw [Nat.cast_add,Nat.cast_one]; rfl,p.one,p.half,p.unit⟩
    obtain ⟨t,run,out⟩ := ih (i+1) (by omega) _ step
    have lt : i < n := by omega
    rw [show (j+1)*(2+2)+2 = (1+1)+(j*(2+2)+2)+2 by omega]
    exact ⟨t,.loop_iter ((lt_eval w p.idx p.len).trans (by simp [lt]))
      ((exec_mul p.arg hy).seq inc) run,out⟩

private def unary : Code real 10 := .seq (.seq (.seq init (loop 4)) shift) (loop 0)
private def cost (n : ℕ) := 4+(n*(2+2)+2)+2+(n*(2+2)+2)

private theorem run (arg : s.regs 0 = .inr x) (len : s.regs 1 = .inr n) :
    ∃ t, Exec w unary s t (cost n) ∧ t.regs 0 = .inr (factor n x) ∧
      t.regs 1 = .inr n ∧ t.mem = s.mem := by
    let f := fun i : ℕ => x / 2^i
    let g := fun i : ℕ => (fun y : ℝ => y*y)^[i] (1+x/2^n)
    have start : ∃ t, Exec w init s t 4 ∧ Phase n f 0 t := by
      refine ⟨_,thenDo 3 exec_zero <| thenDo 2 exec_one <|
        thenDo 1 (exec_rational w (1/2)) exec_one,
        ⟨by simp only [f,pow_zero,div_one]; exact arg,len,rfl,rfl,?_,rfl⟩⟩
      norm_num [Data.set]
    obtain ⟨u,initRun,st⟩ := start
    obtain ⟨v,h,a⟩ := pass 4 (w := w) st (fun i d p =>
      ⟨_,p.half,by simp only [f,pow_succ,← div_div]; ring⟩)
    have mid : ∃ t, Exec w shift v t 2 ∧ Phase n g 0 t :=
      ⟨_,(exec_add a.unit a.arg).seq exec_zero,
        ⟨rfl,a.len,rfl,a.one,a.half,a.unit⟩⟩
    obtain ⟨r,k,b⟩ := mid
    obtain ⟨t,e,c⟩ := pass 0 (w := w) b (fun i d p =>
      ⟨_,p.arg,by rw [show g (i+1) = g i * g i from Function.iterate_succ_apply' ..]⟩)
    have run := ((initRun.seq h).seq k).seq e
    exact ⟨_,run,c.arg,c.len,(Frame.scratch run.within Set.univ rfl).mem_eq⟩

def map := Formula.Unary.scan.program (Formula.Unary.body unary)

theorem map_spec {m p : ℕ} {s : Data real 15}
    (lim : s.regs 1 = .inr m) (len : s.regs 11 = .inl n) (one : s.regs 12 = .inl 1)
    (base : s.regs 13 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w)
    (v : Fin n → ℝ) (input : ∀ j, s.mem (p+j.val) = .inr (v j)) :
    ∃ t, Exec w map s t (n*(8*m+17)+3) ∧ WritesIn w map s (Set.Ico p (p+n)) ∧
      (∀ j, t.mem (p+j.val) = .inr (factor m (v j))) ∧
      (∀ i, Formula.Unary.keep i → t.regs i = s.regs i) ∧
      (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  rw [show n*(8*m+17)+3 = 1+(n*(2+cost m+3+2)+2) by unfold cost; ring]
  exact Formula.Unary.apply_spec (code := unary) (eval := factor m) (c := cost m)
    (fun a b => run a b) rfl lim len one base fit room v input

end RAMLib.BoxSimplex.Factor

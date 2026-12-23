import Algorithms.Machine.Algebraic.Formula.Field
import Algorithms.Machine.Algebraic.Scan
import Algorithms.Foundations.Probability.Quantized

/-! One step of inverse sampling on a dyadic grid. Only interior
boundaries reach the CDF. Two sentinels cover both infinite tails. -/
noncomputable section
namespace RAMLib.Random.Inverse
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Formula

structure Grid where
  bits : ℕ
  terms : ℕ
  radius : ℝ
  offset : ℤ
  mesh : ℝ

def Grid.args (g : Grid) {R : ℕ} (j : Fin R) (x : ℝ) : Fin 6 → ℝ :=
  ![x,g.radius,g.offset,g.mesh,point j,R]

def Grid.cumulative (g : Grid) (e : Expr) {R : ℕ} (j : Fin R) (i : ℕ) :=
  e.eval g.terms (g.args j (Quantized.boundary g.offset g.mesh i))

def Grid.test (g : Grid) (e : Expr) {R : ℕ} (j : Fin R) :=
  InverseCDF.test (2^g.bits) (g.cumulative e j) j

structure Grid.Fits (g : Grid) (w : ℕ) : Prop where
  size : 2*2^g.bits < 2^w
  terms : g.terms < 2^w
  steps : g.bits < 2^w

structure Params (g : Grid) {R : ℕ} (j : Fin R) (s : Data real 32) : Prop where
  terms : s.regs 1 = .inl g.terms
  len : s.regs 24 = .inl g.bits
  radius : s.regs 27 = .inr g.radius
  offset : s.regs 28 = .inr (g.offset:ℝ)
  mesh : s.regs 29 = .inr g.mesh
  ticket : s.regs 30 = .inr (point j)
  den : s.regs 31 = .inr (R:ℝ)

structure State (g : Grid) {R : ℕ} (j : Fin R) (i a b : ℕ) (s : Data real 32)
    : Prop extends Params g j s where
  lo : s.regs 21 = .inl a
  hi : s.regs 22 = .inl b
  idx : s.regs 25 = .inl i

variable {w R i a b : ℕ} {j : Fin R} {g : Grid} {s : Data real 32} {e : Expr}

def boundary (src : Fin 32) : Code real 32 :=
  .seq (.op (.alu .toField 26 ![src])) <|
  .seq (.op (.alu .sub 26 ![26,28])) (.op (.alu .mul 26 ![26,29]))

def middle : Code real 32 :=
  .seq (.op (.const 2 (.word 2))) <|
  .seq (.op (.alu .wordAdd 23 ![21,22])) <|
  .seq (.op (.alu .wordDiv 23 ![23,2])) (boundary 23)

def narrow : Code real 32 :=
  .branch (.test .lt ![30,0]) (.seq (.op (.copy 22 23)) (.op (.copy 22 23))) (.op (.copy 21 23))

def step (e : Expr) : Code real 32 :=
  .seq (.seq middle e.code) <| .seq narrow <|
    .seq (.op (.const 2 (.word 1))) (.op (.alu .wordAdd 25 ![25,2]))

theorem Grid.Fits.two (f : g.Fits w) : 2 < 2^w := by
  have := Nat.two_pow_pos g.bits
  have := f.size
  omega

theorem middle_spec (h : State g j i a b s) (f : g.Fits w)
    (ab : a < b) (le : b ≤ 2^g.bits) :
    ∃ t, Exec w middle s t 6 ∧ State g j i a b t ∧ t.regs 23 = .inl ((a+b)/2) ∧
      t.regs 26 = .inr (Quantized.boundary g.offset g.mesh ((a+b)/2)) ∧ t.mem = s.mem := by
  have sum : a+b < 2^w := by have := f.size; omega
  let m := (a+b)/2
  refine ⟨_,thenDo 5 (exec_word f.two) <|
    thenDo 4 (exec_wordAdd (u := a) (v := b) (by exact h.lo) (by exact h.hi) sum) <|
    thenDo 3 (exec_wordDiv (j := 2) rfl rfl sum f.two (by decide)) <|
    thenDo 2 (exec_toField (i := m) rfl (by unfold m; omega)) <|
    thenDo 1 (exec_sub (x := (m:ℝ)) (y := (g.offset:ℝ)) rfl (by exact h.offset))
      (exec_mul (x := (m:ℝ)-g.offset) (y := g.mesh) rfl (by exact h.mesh)),
    ⟨⟨h.terms,h.len,h.radius,h.offset,h.mesh,h.ticket,h.den⟩,h.lo,h.hi,h.idx⟩,rfl,rfl,rfl⟩

theorem evaluate (h : State g j i a b s) (f : g.Fits w) (ab : a < b)
    (le : b ≤ 2^g.bits) (room : e.depth ≤ 11) :
    ∃ t, Exec w (.seq middle e.code) s t (6+e.cost g.terms) ∧ State g j i a b t ∧
      t.regs 23 = .inl ((a+b)/2) ∧ t.regs 0 = .inr (g.cumulative e j ((a+b)/2)) ∧
      t.mem = s.mem := by
  obtain ⟨u,run,p,mid,arg,mem⟩ := middle_spec h f ab le
  have input : Inputs g.terms (g.args j (Quantized.boundary g.offset g.mesh ((a+b)/2))) u := by
    refine ⟨p.terms,?_⟩
    intro l
    fin_cases l
    · exact arg
    · exact p.radius
    · exact p.offset
    · exact p.mesh
    · exact p.ticket
    · exact p.den
  obtain ⟨t,hc,val,r⟩ := e.spec input (by have := f.two; omega : 1 < 2^w) f.terms (by omega)
  have k (l : Fin 32) (hl : 21 ≤ l.val) := r.reg l (fun h => by have := h.2; omega)
  refine ⟨_,run.seq hc,⟨⟨(r.reg 1 (by simp [scratch])).trans p.terms,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_⟩,(k 23 (by decide)).trans mid,val,r.mem_eq.trans mem⟩
  all_goals apply (k _ (by decide)).trans
  · exact p.len
  · exact p.radius
  · exact p.offset
  · exact p.mesh
  · exact p.ticket
  · exact p.den
  · exact p.lo
  · exact p.hi
  · exact p.idx

end RAMLib.Random.Inverse

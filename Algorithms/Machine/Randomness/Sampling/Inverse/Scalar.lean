import Algorithms.Machine.Randomness.Sampling.Inverse.Search

/-! Turn one finite ticket into a mesh value. The result is written
to register 26. The grid parameters survive for the next ticket. -/
noncomputable section
namespace RAMLib.Random.Inverse
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Formula
variable {w R : ℕ} {j : Fin R} {g : Grid} {s : Data real 32} {e : Expr}

def Grid.digit (g : Grid) (e : Expr) {R : ℕ} (j : Fin R) :=
  InverseCDF.draw (Nat.two_pow_pos g.bits) (g.cumulative e j) j

def Grid.value (g : Grid) (e : Expr) {R : ℕ} (j : Fin R) :=
  Quantized.boundary g.offset g.mesh (g.digit e j).val

def Grid.time (g : Grid) (e : Expr) := 4+(g.bits*((6+e.cost g.terms)+(3+2)+2)+2)+3

structure Setup (g : Grid) (R : ℕ) (s : Data real 32) : Prop where
  terms : s.regs 1 = .inl g.terms
  len : s.regs 24 = .inl g.bits
  radius : s.regs 27 = .inr g.radius
  offset : s.regs 28 = .inr (g.offset:ℝ)
  mesh : s.regs 29 = .inr g.mesh
  den : s.regs 31 = .inr (R:ℝ)

def init : Code real 32 :=
  .seq (.op (.alu .toField 30 ![30])) <|
  .seq (.op (.alu .div 30 ![30,31])) <|
  .seq (.op (.const 21 (.word 0))) (.op (.const 25 (.word 0)))

def scalar (e : Expr) : Code real 32 := .seq (.seq init (loop e)) (boundary 21)

theorem scalar_spec (f : g.Fits w) (room : e.depth ≤ 11) (h : Setup g R s)
    (hi : s.regs 22 = .inl (2^g.bits)) (ticket : s.regs 30 = .inl j.val) (wide : R < 2^w) :
    ∃ t, Exec w (scalar e) s t (g.time e) ∧ t.regs 26 = .inr (g.value e j) ∧
      Setup g R t ∧ t.mem = s.mem := by
  have start : ∃ t, Exec w init s t 4 ∧ State g j 0 0 (2^g.bits) t ∧ t.mem = s.mem := by
    have pos : (R:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by have := j.isLt; omega)).ne'
    exact ⟨_,thenDo 3 (exec_toField ticket (j.isLt.trans wide)) <|
      thenDo 2 (exec_div (x := (j.val:ℝ)) (y := (R:ℝ)) rfl (by exact h.den) pos)
        ((exec_word (Nat.two_pow_pos w)).seq (exec_word (Nat.two_pow_pos w))),
      ⟨⟨h.terms,h.len,h.radius,h.offset,h.mesh,rfl,h.den⟩,rfl,hi,rfl⟩,rfl⟩
  obtain ⟨u,run,p,m⟩ := start
  obtain ⟨t,ex,a,b,c⟩ := loop_spec f room p (Nat.zero_add _) (Nat.zero_add _).symm le_rfl
  have eq : (g.digit e j).val = bisect (g.test e j) g.bits 0 (2^g.bits) := by
    change bisect (g.test e j) (Nat.clog 2 (2^g.bits)) 0 (2^g.bits) = _
    rw [Nat.clog_pow _ _ (by decide)]
  rw [← eq] at b
  let d := (g.digit e j).val
  have fit : d < 2^w := (g.digit e j).isLt.trans (by have := f.size; omega)
  exact ⟨_,(run.seq ex).seq (thenDo 2 (exec_toField b fit) <|
    thenDo 1 (exec_sub (x := (d:ℝ)) (y := (g.offset:ℝ)) rfl (by exact a.offset))
      (exec_mul (x := (d:ℝ)-g.offset) (y := g.mesh) rfl (by exact a.mesh))),
    rfl,⟨a.terms,a.len,a.radius,a.offset,a.mesh,a.den⟩,c.trans m⟩

end RAMLib.Random.Inverse

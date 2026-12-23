import Algorithms.Solvers.Chebyshev.Theory.Momentum
import Algorithms.Matrix.Operator.Basic
import Computation.Algebraic.Winner
import Computation.RAM.Prefix

/-! Scalar setup and normalization for the Chebyshev loop.
Five persistent registers extend the vector operator calling convention. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Momentum Operator

abbrev Machine := Data real 29
abbrev Program := Code real 29
abbrev embed := Registers.initial (by decide : 24 ≤ 29)
abbrev view : Machine → D := Registers.view embed
abbrev lift : Block → Program := Registers.rename embed

structure Weights (m M : ℝ) (i : ℕ) (s : Machine) : Prop where
  center : s.regs 24 = .inr (2 * (M + m))
  spread : s.regs 25 = .inr ((M - m)^2)
  prev : s.regs 26 = .inr (prior m M i)
  curr : s.regs 27 = .inr (current m M i)
  next : s.regs 28 = .inr (2 * weight m M i)

variable {m M : ℝ} {i w p : ℕ} {s t : Machine}

theorem Weights.keep (h : Weights m M i s)
    (k : ∀ j : Fin 29, 24 ≤ j.val → t.regs j = s.regs j) : Weights m M i t :=
  ⟨(k _ (by decide)).trans h.center, (k _ (by decide)).trans h.spread,
   (k _ (by decide)).trans h.prev, (k _ (by decide)).trans h.curr,
   (k _ (by decide)).trans h.next⟩

def seed : Program :=
  .seq (.op (.alu .wordSub 12 ![21,1])) <| .seq (.op (.load 12 12)) <|
  .seq (.op (.alu .add 24 ![12,15])) <| .seq (.op (.alu .add 24 ![24,24])) <|
  .seq (.op (.alu .sub 25 ![12,15])) <| .seq (.op (.alu .mul 25 ![25,25])) <|
  .seq (.op (.const 26 (.rational 0))) <| .seq (.op (.const 27 (.rational 1)))
    (.op (.alu .add 28 ![27,27]))

private theorem keeps {code : Program} {n : ℕ} (run : Exec w code s t n)
    (check : code.ops.all fun o => (Frame.destination o).any fun j =>
      decide (j.val ∈ Set.Ico 2 14 ∨ 24 ≤ j.val)) :
    Preserves (view s) (view t) ∧ t.mem = s.mem := by
  have fr := Frame.scratch run.within {j | j.val ∈ Set.Ico 2 14 ∨ 24 ≤ j.val} check
  refine ⟨fun j hj => fr.reg (embed j) ?_,fr.mem_eq⟩
  change ¬ (j.val ∈ Set.Ico 2 14 ∨ 24 ≤ j.val)
  exact (by decide : ∀ l : Reg, Live l → ¬ (l.val ∈ Set.Ico 2 14 ∨ 24 ≤ l.val)) j hj

theorem seed_spec (h₁ : s.regs 1 = .inl 1) (ptr : s.regs 21 = .inl (p+1))
    (lo : s.regs 15 = .inr m) (hi : s.mem p = .inr M) (room : p+1 < 2^w) :
    ∃ t, Exec w seed s t 9 ∧ Weights m M 0 t ∧ Preserves (view s) (view t) ∧ t.mem = s.mem := by
  suffices ∃ t, Exec w seed s t 9 ∧ Weights m M 0 t by
    obtain ⟨t,ex,ok⟩ := this
    exact ⟨t,ex,ok,keeps ex rfl⟩
  unfold seed
  refine ⟨_,thenDo 8 (exec_wordSub ptr h₁ room (by omega)) <|
    thenDo 7 (exec_read (a := p) (v := .inr M) rfl hi (by omega) rfl) <|
    thenDo 6 (exec_add (x := M) rfl (by exact lo)) <|
    thenDo 5 (exec_add (x := M+m) (y := M+m) rfl rfl) <|
    thenDo 4 (exec_sub (x := M) (by rfl) (by exact lo)) <|
    thenDo 3 (exec_mul (x := M-m) (y := M-m) rfl rfl) <|
    thenDo 2 exec_zero <| thenDo 1 exec_one
      (exec_add (x := 1) (y := 1) rfl rfl),⟨?_,?_,rfl,rfl,?_⟩⟩
  · rw [two_mul]; rfl
  · rw [sq]; rfl
  · rw [weight,mul_one,one_add_one_eq_two.symm]; rfl

def advance : Program :=
  .seq (.op (.alu .mul 6 ![25,26])) <| .seq (.op (.alu .mul 11 ![24,27])) <|
  .seq (.op (.alu .sub 11 ![11,6])) <| .seq (.op (.alu .add 7 ![27,27])) <|
  .seq (.op (.alu .add 7 ![7,7])) <| .seq (.op (.copy 26 28)) <|
  .seq (.op (.copy 27 11)) (.op (.copy 28 11))

theorem advance_spec (w : ℕ) (h : Weights m M i s) :
    ∃ t, Exec w advance s t 8 ∧ Weights m M (i+1) t ∧
      t.regs 6 = .inr (c m M i) ∧ t.regs 7 = .inr (4 * current m M i) ∧
      t.regs 11 = .inr (d m M i) := by
  unfold advance
  refine ⟨_,thenDo 7 (exec_mul h.spread h.prev) <|
    thenDo 6 (exec_mul (by exact h.center) (by exact h.curr)) <|
    thenDo 5 (exec_sub (x := 2*(M+m) * current m M i) (y := c m M i) rfl rfl) <|
    thenDo 4 (exec_add (by exact h.curr) (by exact h.curr)) <|
    thenDo 3 (exec_add (x := current m M i + current m M i)
      (y := current m M i + current m M i) rfl rfl) <|
    thenDo 2 (exec_realCopy (by exact h.next)) <|
    thenDo 1 (exec_realCopy (u := d m M i) rfl)
      (exec_realCopy (u := d m M i) rfl),
    ⟨h.center,h.spread,rfl,?_,?_⟩,rfl,?_,rfl⟩
  · rw [current,← d_eq]; rfl
  · rw [← d_eq]; rfl
  · rw [show (4:ℝ) * current m M i = (current m M i + current m M i) +
      (current m M i + current m M i) by ring]; rfl

def normalize : Program :=
  .seq advance <| .seq (checkedDiv 6 11 12) (checkedDiv 7 11 12)

theorem normalize_spec (w : ℕ) (h : Weights m M i s) :
    ∃ t, Exec w normalize s t 16 ∧ Weights m M (i+1) t ∧
      (view t).regs 6 = .inr (c m M i / d m M i) ∧
      (view t).regs 7 = .inr ((4 * current m M i) / d m M i) ∧
      Preserves (view s) (view t) ∧ t.mem = s.mem := by
  obtain ⟨a,ex,ha,cc,qq,dd⟩ := advance_spec w h
  obtain ⟨b,f,β,_,fr⟩ := checkedDiv_spec (flag := 12) w cc dd (by decide) (by decide)
  obtain ⟨t,g,α,_,gr⟩ := checkedDiv_spec (flag := 12) w
    ((fr.reg 7 (by decide)).trans qq) ((fr.reg 11 (by decide)).trans dd) (by decide) (by decide)
  have run : Exec w normalize s t 16 := ex.seq (f.seq g)
  refine ⟨t,run,ha.keep ?_,(gr.reg 6 (by decide)).trans β,α,keeps run rfl⟩
  exact fun j hj => (gr.reg j (by simp; omega)).trans (fr.reg j (by simp; omega))

end MatrixAlgorithms.Chebyshev.RAM

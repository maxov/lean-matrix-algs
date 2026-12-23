module
public import Algorithms.Machine.Algebraic.Literal
public import Algorithms.Machine.Algebraic.Select
public import Algorithms.Machine.Algebraic.Order
public import Algorithms.Machine.RAM.Prefix

/-! Operations for arithmetic formulas. Unary routines have a shared
word parameter and may use the first ten registers. Division follows
the field convention even when a speculative branch divides by zero. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Formula
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w n : ℕ} {x y : ℝ}

structure Unary where
  eval : ℕ → ℝ → ℝ
  cost : ℕ → ℕ
  code : Code real 10
  spec : ∀ {w n x} {s : Data real 10}, s.regs 0 = .inr x → s.regs 1 = .inl n →
    1 < 2^w → n < 2^w →
    ∃ t, Exec w code s t (cost n) ∧ t.regs 0 = .inr (eval n x) ∧
      t.regs 1 = .inl n ∧ t.mem = s.mem

def negative : Unary where
  eval _ x := if x < 0 then 1 else 0
  cost _ := 5
  code := .seq (.op (.const 2 (.rational 0))) <|
    .seq (.op (.const 3 (.rational 1))) (selectField (.test .lt ![0,2]) 0 3 2)
  spec := by
    intro w n x s arg len _ _
    let t := (s.set 2 (.inr 0)).set 3 (.inr 1)
    obtain ⟨u,h,val,f⟩ := selectField_spec (s := t) (j := 3) (k := 2) (x := 1) (y := 0)
      0 (lt_eval (K := ℝ) (a := 0) (b := 2) (x := x) (y := 0) w (by exact arg) rfl) rfl rfl
    exact ⟨_,exec_zero.seq (exec_one.seq h),val,(f.reg 1 (by decide)).trans len,f.mem_eq⟩

inductive Binary | add | sub | mul | div

def Binary.eval : Binary → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def Binary.cost : Binary → ℕ
  | .div => 6
  | _ => 1

def Binary.code (i : Fin 32) : Binary → Code real 32
  | .add => .op (.alu .add 0 ![i,0])
  | .sub => .op (.alu .sub 0 ![i,0])
  | .mul => .op (.alu .mul 0 ![i,0])
  | .div => .seq (.op (.copy 2 0)) (.seq (.op (.copy 0 i)) (checkedDiv 0 2 3))

def scratch (d : ℕ) : Set (Fin 32) := {i | i ≠ 1 ∧ i.val < 10+d}

theorem changed {s : Data real 32} {d : ℕ} {i : Fin 32}
    (hi : i ∈ scratch d) (v : real.Value) : Frame (scratch d) ∅ s (s.set i v) :=
  (Frame.set ..).mono (Set.singleton_subset_iff.mpr hi) Set.Subset.rfl

theorem Binary.spec (o : Binary) (w : ℕ) {s : Data real 32} {i : Fin 32}
    (hi : 10 ≤ i.val) (hx : s.regs i = .inr x) (hy : s.regs 0 = .inr y) :
    ∃ t, Exec w (o.code i) s t o.cost ∧ t.regs 0 = .inr (o.eval x y) ∧
        Frame (scratch 0) ∅ s t := by
  have z : (0 : Fin 32) ∈ scratch 0 := ⟨by decide,by decide⟩
  cases o with
  | add => exact ⟨_,exec_add hx hy,rfl,changed z _⟩
  | sub => exact ⟨_,exec_sub hx hy,rfl,changed z _⟩
  | mul => exact ⟨_,exec_mul hx hy,rfl,changed z _⟩
  | div =>
    have ne : i ≠ 2 := by omega
    have left : (s.set 2 (.inr y)).regs i = .inr x := by simp [Data.set,ne,hx]
    let t := (s.set 2 (.inr y)).set 0 (.inr x)
    obtain ⟨u,h,val,_,f⟩ := checkedDiv_spec (s := t) (a := 0) (b := 2) (flag := 3)
      (x := x) (y := y) w rfl rfl (by decide) (by decide)
    exact ⟨_,(exec_realCopy hy).seq ((exec_realCopy left).seq h),val,
      (changed (⟨by decide,by decide⟩ : (2 : Fin 32) ∈ scratch 0) _).trans ((changed z _).trans
        (f.mono (by simp [Set.insert_subset_iff,scratch]) Set.Subset.rfl))⟩

end RAMLib.Algebraic.Formula

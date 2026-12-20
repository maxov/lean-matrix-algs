import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite, scoped structured RAM. The Boolean instruction-set parameter is
static. The public Cmd and Program use the small language. Only the extended
language permits integer quotient/remainder and scalar min/max. -/
namespace RealRAM
noncomputable section

abbrev BankId := ℕ
abbrev Env (d : ℕ) := Fin d → ℕ
def emptyEnv : Env 0 := Fin.elim0
def push {d : ℕ} (i : ℕ) (e : Env d) : Env (d+1) := Fin.cases i e

structure Memory where
  nat : BankId → ℕ → ℕ
  scalar : BankId → ℕ → ℝ

def Memory.write (s : Memory) (b i : ℕ) (x : ℝ) : Memory :=
  { s with scalar := Function.update s.scalar b (Function.update (s.scalar b) i x) }

def Memory.writeNat (s : Memory) (b i x : ℕ) : Memory :=
  { s with nat := Function.update s.nat b (Function.update (s.nat b) i x) }

inductive NatExpr (d : ℕ) (ext : Bool := false) where
  | lit (n : ℕ)
  | index (level : Fin d)
  | load (b : BankId) (i : NatExpr d ext)
  | add (x y : NatExpr d ext)
  | sub (x y : NatExpr d ext)
  | mul (x y : NatExpr d ext)
  | quot (x y : NatExpr d ext) (enabled : ext = true := by rfl)
  | rem (x y : NatExpr d ext) (enabled : ext = true := by rfl)
  deriving Repr

inductive ScalarExpr (d : ℕ) (ext : Bool := false) where
  | zero
  | one
  | cast (i : NatExpr d ext)
  | load (b : BankId) (i : NatExpr d ext)
  | add (x y : ScalarExpr d ext)
  | sub (x y : ScalarExpr d ext)
  | mul (x y : ScalarExpr d ext)
  | div (x y : ScalarExpr d ext)
  | min (x y : ScalarExpr d ext) (enabled : ext = true := by rfl)
  | max (x y : ScalarExpr d ext) (enabled : ext = true := by rfl)
  deriving Repr

inductive Test (d : ℕ) (ext : Bool := false) where
  | lt (x y : NatExpr d ext)
  | eq (x y : NatExpr d ext)
  | below (x y : ScalarExpr d ext)
  | equal (x y : ScalarExpr d ext)
  deriving Repr

inductive Code (ext : Bool) : ℕ → Type where
  | skip {d} : Code ext d
  | store {d} (b : BankId) (i : NatExpr d ext) (x : ScalarExpr d ext) : Code ext d
  | storeNat {d} (b : BankId) (i x : NatExpr d ext) : Code ext d
  | seq {d} (p q : Code ext d) : Code ext d
  | branch {d} (test : Test d ext) (yes no : Code ext d) : Code ext d
  | forRange {d} (count : NatExpr d ext) (body : Code ext (d+1)) : Code ext d
  | guardedLoop {d} (fuel : NatExpr d ext) (stop : Test d ext) (body : Code ext d) : Code ext d
  | block {d} (body : Code ext 0) : Code ext d
  deriving Repr

abbrev Cmd := Code false
abbrev Program := Cmd 0
abbrev Extended := Code true
infixr:60 " ;; " => Code.seq

structure Usage where
  steps : ℕ
  peakNat : ℕ
  deriving Repr

def Usage.append (a b : Usage) : Usage := ⟨a.steps + b.steps, max a.peakNat b.peakNat⟩

structure Result (α : Type) where
  value : α
  usage : Usage

variable {d : ℕ} {ext : Bool}

/- Expressions have a static step count. Separate projections make it
possible to reason about values without expanding the resource calculation. -/
def NatExpr.read (e : Env d) (s : Memory) : NatExpr d ext → ℕ
  | .lit n => n
  | .index j => e j
  | .load b i => s.nat b (i.read e s)
  | .add x y => x.read e s + y.read e s
  | .sub x y => x.read e s - y.read e s
  | .mul x y => x.read e s * y.read e s
  | .quot x y _ => x.read e s / y.read e s
  | .rem x y _ => x.read e s % y.read e s

def NatExpr.cost : NatExpr d ext → ℕ
  | .lit _ | .index _ => 1
  | .load _ i => i.cost + 1
  | .add x y | .sub x y | .mul x y | .quot x y _ | .rem x y _ => x.cost + y.cost + 1

def NatExpr.peak (e : Env d) (s : Memory) : NatExpr d ext → ℕ
  | .lit n => n
  | .index j => e j
  | .load b i => max (i.peak e s) (max b (s.nat b (i.read e s)))
  | .add x y => max (max (x.peak e s) (y.peak e s)) (x.read e s + y.read e s)
  | .mul x y => max (max (x.peak e s) (y.peak e s)) (x.read e s * y.read e s)
  | .sub x y | .quot x y _ | .rem x y _ => max (x.peak e s) (y.peak e s)

theorem NatExpr.le_peak (x : NatExpr d ext) (e : Env d) (s : Memory) :
    x.read e s ≤ x.peak e s := by
  induction x with
  | lit | index => exact le_rfl
  | load | add | mul => simp [read, peak]
  | sub x y hx _ => exact (Nat.sub_le _ _).trans (le_max_of_le_left hx)
  | quot x y _ hx _ => exact (Nat.div_le_self _ _).trans (le_max_of_le_left hx)
  | rem x y _ hx _ => exact (Nat.mod_le _ _).trans (le_max_of_le_left hx)

def NatExpr.eval (e : Env d) (s : Memory) (x : NatExpr d ext) : Result ℕ :=
  ⟨x.read e s, x.cost, x.peak e s⟩

/-- Standard Mathlib real division is total, including x / 0 = 0. -/
def ScalarExpr.read (e : Env d) (s : Memory) : ScalarExpr d ext → ℝ
  | .zero => 0
  | .one => 1
  | .cast i => (i.read e s : ℝ)
  | .load b i => s.scalar b (i.read e s)
  | .add x y => x.read e s + y.read e s
  | .sub x y => x.read e s - y.read e s
  | .mul x y => x.read e s * y.read e s
  | .div x y => x.read e s / y.read e s
  | .min x y _ => Min.min (x.read e s) (y.read e s)
  | .max x y _ => Max.max (x.read e s) (y.read e s)

def ScalarExpr.cost : ScalarExpr d ext → ℕ
  | .zero | .one => 1
  | .cast i | .load _ i => i.cost + 1
  | .add x y | .sub x y | .mul x y | .div x y => x.cost + y.cost + 1
  | .min x y _ | .max x y _ => x.cost + y.cost + 2

def ScalarExpr.peak (e : Env d) (s : Memory) : ScalarExpr d ext → ℕ
  | .zero | .one => 0
  | .cast i => i.peak e s
  | .load b i => Max.max b (i.peak e s)
  | .add x y | .sub x y | .mul x y | .div x y | .min x y _ | .max x y _ =>
    Max.max (x.peak e s) (y.peak e s)

def ScalarExpr.eval (e : Env d) (s : Memory) (x : ScalarExpr d ext) : Result ℝ :=
  ⟨x.read e s, x.cost, x.peak e s⟩

def Test.read (e : Env d) (s : Memory) : Test d ext → Bool
  | .lt x y => decide (x.read e s < y.read e s)
  | .eq x y => decide (x.read e s = y.read e s)
  | .below x y => decide (x.read e s < y.read e s)
  | .equal x y => decide (x.read e s = y.read e s)

def Test.cost : Test d ext → ℕ
  | .lt x y | .eq x y => x.cost + y.cost + 1
  | .below x y | .equal x y => x.cost + y.cost + 1

def Test.peak (e : Env d) (s : Memory) : Test d ext → ℕ
  | .lt x y | .eq x y => max (x.peak e s) (y.peak e s)
  | .below x y | .equal x y => max (x.peak e s) (y.peak e s)

def Test.eval (e : Env d) (s : Memory) (x : Test d ext) : Result Bool :=
  ⟨x.read e s, x.cost, x.peak e s⟩

def iterations (body : ℕ → Memory → Result Memory) (s : Memory) : ℕ → Result Memory
  | 0 => ⟨s, 0, 0⟩
  | k+1 =>
    let a := iterations body s k
    let b := body k a.value
    ⟨b.value, a.usage.append (b.usage.append ⟨2, k+1⟩)⟩

/-- No test at exhausted fuel. The invisible counter never exceeds the
already measured fuel operand. A successful stop still pays for its decision. -/
def guarded (test : Memory → Result Bool) (body : Memory → Result Memory) :
    ℕ → Memory → Result Memory
  | 0, s => ⟨s, 0, 0⟩
  | k+1, s =>
    let t := test s
    let fee := t.usage.append ⟨1, 0⟩
    if t.value then ⟨s, fee⟩
    else
      let a := body s
      let b := guarded test body k a.value
      ⟨b.value, (fee.append (a.usage.append ⟨2, 0⟩)).append b.usage⟩

def Code.run : {d : ℕ} → Code ext d → Env d → Memory → Result Memory
  | _, .skip, _, s => ⟨s, 0, 0⟩
  | _, .store b i x, e, s =>
    let a := i.eval e s
    let v := x.eval e s
    ⟨s.write b a.value v.value, (a.usage.append v.usage).append ⟨1,b⟩⟩
  | _, .storeNat b i x, e, s =>
    let a := i.eval e s
    let v := x.eval e s
    ⟨s.writeNat b a.value v.value, (a.usage.append v.usage).append ⟨1,b⟩⟩
  | _, .seq p q, e, s =>
    let a := p.run e s
    let b := q.run e a.value
    ⟨b.value, a.usage.append b.usage⟩
  | _, .branch t p q, e, s =>
    let u := t.eval e s
    let a := if u.value then p.run e s else q.run e s
    ⟨a.value, (u.usage.append ⟨1,0⟩).append a.usage⟩
  | _, .forRange n p, e, s =>
    let u := n.eval e s
    let a := iterations (fun i => p.run (push i e)) s u.value
    ⟨a.value, (u.usage.append ⟨1,0⟩).append a.usage⟩
  | _, .guardedLoop n t p, e, s =>
    let u := n.eval e s
    let a := guarded (t.eval e) (p.run e) u.value s
    ⟨a.value, (u.usage.append ⟨1,0⟩).append a.usage⟩
  | _, .block p, _, s => p.run emptyEnv s

export Code (run)

def Code.times (count : NatExpr d ext) (body : Code ext 0) : Code ext d :=
  .forRange count (.block body)

namespace Cmd
export _root_.RealRAM.Code (skip store storeNat seq branch forRange guardedLoop block times run)
end Cmd

theorem zeroSteps (p : Code ext d) (e : Env d) (s : Memory)
    (h : (run p e s).usage.steps = 0) : (run p e s).value = s := by
  induction p generalizing s with
  | skip => rfl
  | seq p q hp hq =>
    change (p.run e s).usage.steps + (q.run e (p.run e s).value).usage.steps = 0 at h
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp h
    exact (hq _ _ b).trans (hp _ _ a)
  | block p ih => exact ih emptyEnv s h
  | store | storeNat | branch | forRange | guardedLoop => simp [run, Usage.append] at h

end
end RealRAM

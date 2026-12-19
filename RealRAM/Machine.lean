import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite programs for a two-sorted, structured Real RAM. Each expression is
a tree of machine operations. Lean functions occur in the *semantics*, never
as operands or continuations in the syntax. -/
namespace RealRAM
noncomputable section

abbrev Bank := ℕ
abbrev Env := List ℕ

structure Mem where
  nat : Bank → ℕ → ℕ
  real : Bank → ℕ → ℝ

def Mem.write (s : Mem) (b : Bank) (i : ℕ) (x : ℝ) : Mem :=
  { s with real := Function.update s.real b (Function.update (s.real b) i x) }

def Mem.writeNat (s : Mem) (b : Bank) (i x : ℕ) : Mem :=
  { s with nat := Function.update s.nat b (Function.update (s.nat b) i x) }

inductive Addr where
  | lit (n : ℕ)
  | index (depth : ℕ)
  | load (b : Bank) (i : Addr)
  | add (x y : Addr)
  | sub (x y : Addr)
  | mul (x y : Addr)
  | quot (x y : Addr)
  | rem (x y : Addr)
  deriving Repr

def Addr.eval (e : Env) (s : Mem) : Addr → ℕ
  | .lit n => n
  | .index d => e[d]?.getD 0
  | .load b i => s.nat b (i.eval e s)
  | .add x y => x.eval e s + y.eval e s
  | .sub x y => x.eval e s - y.eval e s
  | .mul x y => x.eval e s * y.eval e s
  | .quot x y => x.eval e s / y.eval e s
  | .rem x y => x.eval e s % y.eval e s

def Addr.cost : Addr → ℕ
  | .lit _ | .index _ => 1
  | .load _ i => i.cost + 1
  | .add x y | .sub x y | .mul x y | .quot x y | .rem x y => x.cost + y.cost + 1

inductive Expr where
  | zero
  | one
  | cast (i : Addr)
  | load (b : Bank) (i : Addr)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | div (x y : Expr)
  | min (x y : Expr)
  | max (x y : Expr)
  deriving Repr

def Expr.eval (e : Env) (s : Mem) : Expr → ℝ
  | .zero => 0
  | .one => 1
  | .cast i => (i.eval e s : ℝ)
  | .load b i => s.real b (i.eval e s)
  | .add x y => x.eval e s + y.eval e s
  | .sub x y => x.eval e s - y.eval e s
  | .mul x y => x.eval e s * y.eval e s
  | .div x y => x.eval e s / y.eval e s
  | .min x y => Min.min (x.eval e s) (y.eval e s)
  | .max x y => Max.max (x.eval e s) (y.eval e s)

def Expr.cost : Expr → ℕ
  | .zero | .one => 1
  | .cast i | .load _ i => i.cost + 1
  | .add x y | .sub x y | .mul x y | .div x y => x.cost + y.cost + 1
  | .min x y | .max x y => x.cost + y.cost + 2

inductive Test where
  | lt (x y : Addr)
  | below (x y : Expr)
  deriving Repr

def Test.eval (e : Env) (s : Mem) : Test → Bool
  | .lt x y => decide (x.eval e s < y.eval e s)
  | .below x y => decide (x.eval e s < y.eval e s)

def Test.cost : Test → ℕ
  | .lt x y => x.cost + y.cost + 1
  | .below x y => x.cost + y.cost + 1

inductive Cmd where
  | skip
  | store (b : Bank) (i : Addr) (x : Expr)
  | storeNat (b : Bank) (i x : Addr)
  | seq (p q : Cmd)
  | branch (test : Test) (yes no : Cmd)
  | loop (count : Addr) (body : Cmd)
  | guardedLoop (fuel : Addr) (stop : Test) (body : Cmd)
  | block (body : Cmd)
  deriving Repr

infixr:60 " ;; " => Cmd.seq

/-- One unit of setup (charged by the caller), then two per iteration
for the counter update and back edge. -/
def steps (body : ℕ → Mem → Mem × ℕ) (s : Mem) : ℕ → Mem × ℕ
  | 0 => (s, 0)
  | k+1 =>
    let r := steps body s k
    let t := body k r.1
    (t.1, r.2 + (t.2 + 2))

/-- The stop test precedes the body. No test at exhausted fuel. -/
def guarded (test : Mem → Bool) (fee : ℕ) (body : Mem → Mem × ℕ) :
    ℕ → Mem → Mem × ℕ
  | 0, s => (s, 0)
  | k+1, s =>
    if test s then (s, fee)
    else
      let t := body s
      let r := guarded test fee body k t.1
      (r.1, fee + (t.2 + 2) + r.2)

/-- Denotation and exact time. A block gives a subprogram a fresh lexical
counter environment while sharing the caller's entire memory. -/
def Cmd.run : Cmd → Env → Mem → Mem × ℕ
  | .skip, _, s => (s, 0)
  | .store b i x, e, s => (s.write b (i.eval e s) (x.eval e s), i.cost + x.cost + 1)
  | .storeNat b i x, e, s => (s.writeNat b (i.eval e s) (x.eval e s), i.cost + x.cost + 1)
  | .seq p q, e, s =>
    let a := p.run e s
    let b := q.run e a.1
    (b.1, a.2 + b.2)
  | .branch t p q, e, s =>
    let a := if t.eval e s then p.run e s else q.run e s
    (a.1, t.cost + 1 + a.2)
  | .loop n p, e, s =>
    let a := steps (fun i => p.run (i :: e)) s (n.eval e s)
    (a.1, n.cost + 1 + a.2)
  | .guardedLoop n t p, e, s =>
    let a := guarded (fun m => t.eval e m) (t.cost + 1) (p.run e) (n.eval e s) s
    (a.1, n.cost + 1 + a.2)
  | .block p, _, s => p.run [] s

def Cmd.times (count : Addr) (body : Cmd) := Cmd.loop count (.block body)

/-- Sanity check on the cost model. Even a branch or empty loop must
pay to inspect its condition or bound. -/
theorem Cmd.unchanged_of_free (p : Cmd) (e : Env) (s : Mem) (h : (p.run e s).2 = 0) :
    (p.run e s).1 = s := by
  induction p generalizing e s with
  | skip => rfl
  | seq p q hp hq =>
    change (p.run e s).2 + (q.run e (p.run e s).1).2 = 0 at h
    obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp h
    exact (hq _ _ b).trans (hp _ _ a)
  | block p ih => exact ih [] s h
  | store | storeNat | branch | loop | guardedLoop => simp [Cmd.run] at h

end
end RealRAM

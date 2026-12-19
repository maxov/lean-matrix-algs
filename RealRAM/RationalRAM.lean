import RealRAM.Machine
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas

namespace RealRAM.Rational
noncomputable section

structure State where
  nat : BankId → ℕ → ℕ
  scalar : BankId → ℕ → ℚ

def cast (s : State) : Memory := ⟨s.nat,fun b i => s.scalar b i⟩
def header (s : State) : Memory := ⟨s.nat,0⟩
def lift (r : Result State) : Result Memory := ⟨cast r.value,r.usage⟩

def store (s : State) (b i : ℕ) (x : ℚ) : State :=
  {s with scalar := Function.update s.scalar b (Function.update (s.scalar b) i x)}
def storeNat (s : State) (b i x : ℕ) : State :=
  {s with nat := Function.update s.nat b (Function.update (s.nat b) i x)}

theorem cast_store (s : State) (b i : ℕ) (x : ℚ) :
    cast (store s b i x) = (cast s).write b i x := by
  simp only [cast,store,Memory.write,Memory.mk.injEq,true_and]
  funext a j
  by_cases h : a = b
  · subst a
    by_cases g : j = i <;> simp [g]
  simp [h]

variable {d : ℕ} {ext : Bool}
theorem address (e : Env d) (s : State) (a : NatExpr d ext) :
    a.read e (header s) = a.read e (cast s) := by
  induction a <;> simp [NatExpr.read, *]; rfl

theorem natPeak (e : Env d) (s : State) (a : NatExpr d ext) :
    a.peak e (header s) = a.peak e (cast s) := by
  induction a <;> simp [NatExpr.peak,address, *]; rfl

def scalar (e : Env d) (s : State) : ScalarExpr d ext → ℚ
  | .zero => 0
  | .one => 1
  | .cast i => i.read e (header s)
  | .load b i => s.scalar b (i.read e (header s))
  | .add x y => scalar e s x + scalar e s y
  | .sub x y => scalar e s x - scalar e s y
  | .mul x y => scalar e s x * scalar e s y
  | .div x y => scalar e s x / scalar e s y
  | .min x y _ => min (scalar e s x) (scalar e s y)
  | .max x y _ => max (scalar e s x) (scalar e s y)

theorem scalar_cast (e : Env d) (s : State) (x : ScalarExpr d ext) :
    (scalar e s x : ℝ) = x.read e (cast s) := by
  induction x <;> simp [scalar,ScalarExpr.read,address, *]; rfl

theorem scalarPeak (e : Env d) (s : State) (x : ScalarExpr d ext) :
    x.peak e (header s) = x.peak e (cast s) := by
  induction x <;> simp [ScalarExpr.peak,natPeak, *]

def test (e : Env d) (s : State) : Test d ext → Bool
  | .eq x y => decide (x.read e (header s) = y.read e (header s))
  | .lt x y => decide (x.read e (header s) < y.read e (header s))
  | .equal x y => decide (scalar e s x = scalar e s y)
  | .below x y => decide (scalar e s x < scalar e s y)

def guardEval (t : Test d ext) (e : Env d) (s : State) : Result Bool :=
  ⟨test e s t,t.cost,t.peak e (header s)⟩

theorem guard_cast (t : Test d ext) (e : Env d) (s : State) :
    guardEval t e s = t.eval e (cast s) := by
  cases t <;> simp [guardEval,Test.eval,Test.peak,Test.read,test,natPeak,
    scalarPeak,← scalar_cast,address]

def loop (body : ℕ → State → Result State) (s : State) : ℕ → Result State
  | 0 => ⟨s,0,0⟩
  | k+1 =>
    let a := loop body s k
    let b := body k a.value
    ⟨b.value,a.usage.append (b.usage.append ⟨2,k+1⟩)⟩

def early (t : State → Result Bool) (body : State → Result State) : ℕ → State → Result State
  | 0,s => ⟨s,0,0⟩
  | k+1,s =>
    let g := t s
    let fee := g.usage.append ⟨1,0⟩
    if g.value then ⟨s,fee⟩
    else
      let a := body s
      let b := early t body k a.value
      ⟨b.value,(fee.append (a.usage.append ⟨2,0⟩)).append b.usage⟩

def execute : {d : ℕ} → Code ext d → Env d → State → Result State
  | _,.skip,_,s => ⟨s,0,0⟩
  | _,.store b i x,e,s =>
    let a := i.eval e (header s)
    ⟨store s b a.value (scalar e s x),
      (a.usage.append ⟨x.cost,x.peak e (header s)⟩).append ⟨1,b⟩⟩
  | _,.storeNat b i x,e,s =>
    let a := i.eval e (header s)
    let v := x.eval e (header s)
    ⟨storeNat s b a.value v.value,(a.usage.append v.usage).append ⟨1,b⟩⟩
  | _,.seq p q,e,s =>
    let a := execute p e s
    let b := execute q e a.value
    ⟨b.value,a.usage.append b.usage⟩
  | _,.branch t p q,e,s =>
    let g := guardEval t e s
    let a := if g.value then execute p e s else execute q e s
    ⟨a.value,(g.usage.append ⟨1,0⟩).append a.usage⟩
  | _,.forRange n p,e,s =>
    let u := n.eval e (header s)
    let a := loop (fun i => execute p (push i e)) s u.value
    ⟨a.value,(u.usage.append ⟨1,0⟩).append a.usage⟩
  | _,.guardedLoop n t p,e,s =>
    let u := n.eval e (header s)
    let a := early (guardEval t e) (execute p e) u.value s
    ⟨a.value,(u.usage.append ⟨1,0⟩).append a.usage⟩
  | _,.block p,_,s => execute p emptyEnv s

theorem agreement (p : Code ext d) (e : Env d) (s : State) :
    lift (execute p e s) = run p e (cast s) := by
  induction p generalizing s with
  | skip => rfl
  | store => simp only [execute,run,lift,NatExpr.eval,ScalarExpr.eval,address,natPeak,
      scalarPeak,cast_store,scalar_cast]
  | storeNat => simp only [execute,run,lift,NatExpr.eval,address,natPeak]; rfl
  | seq p q hp hq =>
    simp only [execute,run,← hp, lift]
    rw [← hq]
    rfl
  | branch t p q hp hq =>
    simp only [execute,run,guard_cast]
    split <;> simp only [← hp,← hq,lift]
  | block p ih => exact ih emptyEnv s
  | forRange n p ih =>
    have h (k : ℕ) : lift (loop (fun i => execute p (push i e)) s k) =
        iterations (fun i => run p (push i e)) (cast s) k := by
      induction k with
      | zero => rfl
      | succ k hk =>
        rw [loop,iterations,← hk]
        simp only [lift,← ih]
    simp only [execute,run,NatExpr.eval,address,natPeak,← h,lift]
  | guardedLoop n t p ih =>
    have h (k : ℕ) (u : State) : lift (early (guardEval t e) (execute p e) k u) =
        guarded (t.eval e) (run p e) k (cast u) := by
      induction k generalizing u with
      | zero => rfl
      | succ k hk =>
        simp only [early,guarded,guard_cast]
        split
        · rfl
        simp only [← ih,lift,← hk]
    simp only [execute,run,NatExpr.eval,address,natPeak,← h,lift]

end
end RealRAM.Rational

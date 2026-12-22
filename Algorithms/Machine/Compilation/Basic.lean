import Algorithms.Machine.Turing.StackStep
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option

/-! A sequential backend. Data arrive in prefix codes on a stack.
All traversal programs are regular, including scans of nested lists. -/
namespace BitComplexity.Wire
abbrev Word := List Bool

inductive Shape where
  | unit
  | bit
  | seq (x y : Shape)
  | many (x : Shape)

inductive Reads : Shape → Word → Prop
  | unit : Reads .unit []
  | bit (b : Bool) : Reads .bit [b]
  | seq {x y s t} : Reads x s → Reads y t → Reads (.seq x y) (s ++ t)
  | nil {x} : Reads (.many x) [false]
  | cons {x s t} : Reads x s → Reads (.many x) t → Reads (.many x) (true :: (s ++ t))

class Format (X : Type) where
  shape : Shape
  encode : X → Word
  valid : ∀ x, Reads shape (encode x)

export Format (encode valid)

variable {X Y Z : Type} [Format X] [Format Y] [Format Z]
def shape (X : Type) [Format X] := Format.shape (X := X)

instance : Format Bool := ⟨.bit,fun b => [b],Reads.bit⟩
instance : Format Unit := ⟨.unit,fun _ => [],fun _ => .unit⟩
def unary : ℕ → Word
  | 0 => [false]
  | n+1 => true :: unary n

instance : Format ℕ where
  shape := .many .unit
  encode := unary
  valid n := by
    induction n with
    | zero => exact .nil
    | succ n ih => exact .cons .unit ih

instance : Format (X × Y) where
  shape := .seq (shape X) (shape Y)
  encode p := encode p.1 ++ encode p.2
  valid p := .seq (valid p.1) (valid p.2)

def series : List X → Word
  | [] => [false]
  | a::l => true :: (encode a ++ series l)

instance : Format (List X) where
  shape := .many (shape X)
  encode := series
  valid l := by
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .cons (valid a) ih

inductive Route where | discard | left | right | both
  deriving DecidableEq

/-- The first stack is data. The other stacks are empty between instructions. -/
structure Stacks where
  data : Word
  l : Word := []
  r : Word := []

def route (m : Route) (w : Word) (s : Stacks) : Stacks :=
  ⟨s.data, if m = .left ∨ m = .both then w.reverse ++ s.l else s.l,
    if m = .right ∨ m = .both then w.reverse ++ s.r else s.r⟩

theorem route_append (m : Route) (x y : Word) (s : Stacks) :
    route m (x ++ y) s = route m y (route m x s) := by
  cases m <;> simp [route]

/-- A fixed stack program. Local instructions use only top symbols.
The routing instructions expand to finite multi-tape controllers. -/
inductive Op where
  | skip | push (b : Bool) | branch (t f : Op) | loop (body : Op)
  | seq (a b : Op)
  | drop (x : Shape) | dup (x : Shape) | swap (x y : Shape)

abbrev Log := List ℕ
def ticks (l : Log) := (l.map fun n => 2*(3*n+1)).sum

/-- Each entry is the number of bits inspected by a routing macro,
or zero for a single control action. Control flow is data dependent. -/
inductive Run : Op → Word → Word → Log → Prop
  | skip (d) : Run .skip d d []
  | push (b d) : Run (.push b) d (b::d) [0]
  | seq {p q d e f l k} : Run p d e l → Run q e f k → Run (.seq p q) d f (l++k)
  | branch {p q b d e l} : Run (if b then p else q) d e l →
      Run (.branch p q) (b::d) e (0::l)
  | stop {p d} : Run (.loop p) (false::d) d [0]
  | loop {p d e f l k} : Run p d e l → Run (.loop p) e f k →
      Run (.loop p) (true::d) f (0::l++k)
  | drop {x w} (d) : Reads x w → Run (.drop x) (w++d) d [w.length]
  | dup {x w} (d) : Reads x w → Run (.dup x) (w++d) (w++(w++d)) [w.length]
  | swap {x y u v} (d) : Reads x u → Reads y v →
      Run (.swap x y) (u++(v++d)) (v++(u++d)) [u.length+v.length]

theorem bound (l : Log) (w : ℕ) (h : ∀ j ∈ l, j ≤ w) :
    ticks l ≤ l.length * (6*w+2) := by
  induction l with
  | nil => simp [ticks]
  | cons i l ih =>
    have g := h i (by simp)
    have u := ih fun j hj => h j (by simp [hj])
    simp only [ticks,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

end BitComplexity.Wire

import BitComplexity.BitArithmetic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

namespace BitComplexity.Bit

inductive Symbol where
  | signs (x y : Bool)
  | digit (b : Bool)
  | sep
  deriving DecidableEq, Fintype

abbrev Stream := List Symbol

/-- Seven stacks. The sign bit selects which of the last two stacks is
active. The inactive stack is unchanged until the next pair. Each stack
is a one-sided tape with its head at the top. Empty reads see a blank. -/
inductive Config where
  | ready (input : Stream) (pos neg : Bits)
  | readX (input : Stream) (sign : Bool) (x acc idle : Bits)
  | readY (input : Stream) (sign : Bool) (x y acc idle : Bits)
  | multiply (input : Stream) (sign : Bool) (x y acc idle : Bits)
  | adding (input : Stream) (sign : Bool) (x y acc idle revY revA : Bits) (carry : Bool)
  | restoreY (input : Stream) (sign : Bool) (x y idle revY revA : Bits)
  | restoreA (input : Stream) (sign : Bool) (x y acc idle revA : Bits)
  | halt (pos neg : Bits)
  | fault

def finish (s : Stream) (neg : Bool) (a z : Bits) : Config :=
  if neg then .ready s z a else .ready s a z

/-- The entire finite control table. All list operations are inspection
of the head, a single pop or a single push on each participating tape. -/
def step : Config → Config
  | .ready [] a z => .halt a z
  | .ready (.signs u v :: s) a z =>
    if u ^^ v then .readX s true [] z a else .readX s false [] a z
  | .readX (.digit b :: s) f x a z => .readX s f (b::x) a z
  | .readX (.sep :: s) f x a z => .readY s f x [] a z
  | .readY (.digit b :: s) f x y a z => .readY s f x (b::y) a z
  | .readY (.sep :: s) f x y a z => .multiply s f x y a z
  | .multiply s f [] [] a z => finish s f a z
  | .multiply s f [] (_::y) a z => .multiply s f [] y a z
  | .multiply s f (false::x) y a z => .multiply s f x (false::y) a z
  | .multiply s f (true::x) y a z => .adding s f x y a z [] [] false
  | .adding s f x [] [] z u v c => .restoreY s f x [] z u (if c then true::v else v)
  | .adding s f x (b::y) [] z u v c =>
    .adding s f x y [] z (b::u) (low b false c::v) (carry b false c)
  | .adding s f x [] (d::a) z u v c =>
    .adding s f x [] a z u (low false d c::v) (carry false d c)
  | .adding s f x (b::y) (d::a) z u v c =>
    .adding s f x y a z (b::u) (low b d c::v) (carry b d c)
  | .restoreY s f x y z (b::u) v => .restoreY s f x (b::y) z u v
  | .restoreY s f x y z [] v => .restoreA s f x y [] z v
  | .restoreA s f x y a z (b::v) => .restoreA s f x y (b::a) z v
  | .restoreA s f x y a z [] => .multiply s f x (false::y) a z
  | .halt a z => .halt a z
  | _ => .fault

def Runs (x y : Config) (bound : ℕ) := ∃ n ≤ bound, step^[n] x = y

namespace Runs
variable {x y z : Config} {m n : ℕ}

theorem one (x : Config) : Runs x (step x) 1 := ⟨1,le_rfl,rfl⟩

theorem seq (h : Runs x y m) (g : Runs y z n) : Runs x z (m+n) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,d⟩ := g
  exact ⟨a+b,Nat.add_le_add ha hb,by rw [add_comm,Function.iterate_add_apply,e,d]⟩

theorem mono (h : Runs x y m) (le : m ≤ n) : Runs x y n :=
  let ⟨i,l,e⟩ := h; ⟨i,l.trans le,e⟩

theorem first (h : Runs (step x) y m) : Runs x y (1+m) := (one x).seq h
end Runs

variable (s : Stream) (f : Bool) (x y a z : Bits)

theorem addScan (u v : Bits) (c : Bool) :
    Runs (.adding s f x y a z u v c)
      (.restoreY s f x [] z (y.reverse ++ u) ((plus y a c).reverse ++ v))
      (y.length+a.length+1) := by
  induction y, a, c using plus.induct generalizing u v with
  | case1 => rw [plus]; exact Runs.one _
  | case2 c h => simp at h; subst c; rw [plus]; exact Runs.one _
  | case3 b y c ih =>
    rw [plus,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
    exact ((ih (b::u) (low b false c::v)).first (x := .adding s f x (b::y) [] z u v c)).mono
      (by simp; omega)
  | case4 d a c ih =>
    rw [plus,List.reverse_cons,List.append_assoc]
    exact ((ih u (low false d c::v)).first (x := .adding s f x [] (d::a) z u v c)).mono
      (by simp; omega)
  | case5 b y d a c ih =>
    rw [plus,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
    exact ((ih (b::u) (low b d c::v)).first (x := .adding s f x (b::y) (d::a) z u v c)).mono
      (by simp; omega)

theorem rewindY (u v : Bits) :
    Runs (.restoreY s f x y z u v) (.restoreA s f x (u.reverse ++ y) [] z v) (u.length+1) := by
  induction u generalizing y with
  | nil => exact Runs.one _
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ((ih (b::y)).first (x := .restoreY s f x y z (b::u) v)).mono (by simp; omega)

theorem rewindA (v : Bits) :
    Runs (.restoreA s f x y a z v) (.multiply s f x (false::y) (v.reverse ++ a) z) (v.length+1) := by
  induction v generalizing a with
  | nil => exact Runs.one _
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ((ih (b::a)).first (x := .restoreA s f x y a z (b::v))).mono (by simp; omega)

theorem addShift :
    Runs (.multiply s f (true::x) y a z)
      (.multiply s f x (false::y) (plus y a false) z)
      (2*y.length+a.length+(plus y a false).length+4) := by
  have scan := (Runs.one (.multiply s f (true::x) y a z)).seq (addScan s f x y a z [] [] false)
  simp only [List.append_nil] at scan
  have rev := scan.seq (rewindY s f x [] z _ _)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at rev
  have done := rev.seq (rewindA s f x y [] z _)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at done
  exact done.mono (by omega)

theorem multiply (w : ℕ) (len : x.length+y.length ≤ w) (ha : a.length ≤ w)
    (fit : value a + value x * value y < 2^w) :
    Runs (.multiply s f x y a z) (finish s f (mac x y a) z)
      ((x.length+1)*(4*w+4)) := by
  induction x generalizing y a with
  | nil =>
    have clear (y : Bits) : Runs (.multiply s f [] y a z) (finish s f a z) (y.length+1) := by
      induction y with
      | nil => exact Runs.one _
      | cons b y ih =>
        exact (ih.first (x := .multiply s f [] (b::y) a z)).mono (by simp; omega)
    exact (clear y).mono (by simp; omega)
  | cons b x ih =>
    simp only [List.length_cons] at len ⊢
    rw [Nat.succ_mul,mac]
    have eq : value (if b then plus y a false else a) + value x * value (false::y) =
        value a + value (b::x) * value y := by
      cases b <;> simp [value,plus_value] <;> ring
    have size : (if b then plus y a false else a).length ≤ w := by
      split
      next h =>
        rw [ite_eq_left h] at eq
        exact plus_width _ _ _ _ (by omega) ha (by omega)
      exact ha
    have rest := ih (false::y) _ (by simp; omega) size (eq.trans_lt fit)
    cases b
    · exact (rest.first (x := .multiply s f (false::x) y a z)).mono (by omega)
    · simp only [ite_true] at size
      exact ((addShift s f x y a z).seq rest).mono (by omega)

end BitComplexity.Bit

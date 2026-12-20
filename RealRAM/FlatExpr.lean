import RealRAM.Flat

namespace RealRAM.Flat
noncomputable section
variable {ext : Bool} {d w : ℕ}

def nat : NatExpr d ext → Block
  | .lit n => (.op (.lit n))
  | .index j => (.op (.index j))
  | .load b i => .seq (nat i) (.op (.loadN b))
  | .add x y => .seq (.seq (nat x) (nat y)) (.op (.nat .add))
  | .sub x y => .seq (.seq (nat x) (nat y)) (.op (.nat .sub))
  | .mul x y => .seq (.seq (nat x) (nat y)) (.op (.nat .mul))
  | .quot x y _ => .seq (.seq (nat x) (nat y)) (.op (.nat .quot))
  | .rem x y _ => .seq (.seq (nat x) (nat y)) (.op (.nat .rem))

def real : ScalarExpr d ext → Block
  | .zero => (.op .zero)
  | .one => (.op .one)
  | .cast i => .seq (nat i) (.op .cast)
  | .load b i => .seq (nat i) (.op (.loadR b))
  | .add x y => .seq (.seq (real x) (real y)) (.op (.real .add))
  | .sub x y => .seq (.seq (real x) (real y)) (.op (.real .sub))
  | .mul x y => .seq (.seq (real x) (real y)) (.op (.real .mul))
  | .div x y => .seq (.seq (real x) (real y)) (.op (.real .div))
  | .min x y _ => .seq (.seq (real x) (real y)) (.op (.real .min))
  | .max x y _ => .seq (.seq (real x) (real y)) (.op (.real .max))

def test : Test d ext → Block
  | .lt x y => .seq (.seq (nat x) (nat y)) (.op (.testN true))
  | .eq x y => .seq (.seq (nat x) (nat y)) (.op (.testN false))
  | .below x y => .seq (.seq (real x) (real y)) (.op (.testR true))
  | .equal x y => .seq (.seq (real x) (real y)) (.op (.testR false))

def Scope (e : Env d) (r : Reg) := ∀ i, r.idx[i.val]? = some (e i)
def N (r : Reg) (v : ℕ) := {r with ns := v::r.ns}
def R (r : Reg) (v : ℝ) := {r with rs := v::r.rs}

theorem nat_spec (x : NatExpr d ext) (e : Env d) (s : Memory) (r : Reg)
    (scope : Scope e r) (peak : x.peak e s < 2^w) :
    Fragment (nat x) (pack w s,r) (pack w s,N r (x.read e s)) x.cost := by
  have small := (x.le_peak e s).trans_lt peak
  induction x generalizing r with
  | lit n =>
    apply primitive
    exact ite_eq_left small
  | index j =>
    apply primitive
    simp only [perform,scope j,Option.bind_some]
    exact ite_eq_left small
  | load b i ih =>
    simp only [NatExpr.peak,max_lt_iff] at peak
    apply (ih r scope peak.1 ((i.le_peak e s).trans_lt peak.1)).seq
    apply primitive
    have hi := (i.le_peak e s).trans_lt peak.1
    simp [perform,N,peak.2.1,hi,pack,NatExpr.read,Nat.mod_eq_of_lt peak.2.2]
  | add x y hx hy | sub x y hx hy | mul x y hx hy | quot x y _ hx hy | rem x y _ hx hy =>
    have px : x.peak e s < 2^w := by simp only [NatExpr.peak,max_lt_iff] at peak; tauto
    have py : y.peak e s < 2^w := by simp only [NatExpr.peak,max_lt_iff] at peak; tauto
    apply ((hx r scope px ((x.le_peak e s).trans_lt px)).seq
      (hy (N r (x.read e s)) scope py ((y.le_peak e s).trans_lt py))).seq
    apply primitive
    exact ite_eq_left small

theorem real_spec (x : ScalarExpr d ext) (e : Env d) (s : Memory) (r : Reg)
    (scope : Scope e r) (peak : x.peak e s < 2^w) :
    Fragment (real x) (pack w s,r) (pack w s,R r (x.read e s)) x.cost := by
  induction x generalizing r with
  | zero | one => apply primitive; rfl
  | cast i =>
    apply (nat_spec i e s r scope peak).seq
    apply primitive; rfl
  | load b i =>
    simp only [ScalarExpr.peak,max_lt_iff] at peak
    apply (nat_spec i e s r scope peak.2).seq
    apply primitive
    have hi := (i.le_peak e s).trans_lt peak.2
    simp [perform,N,R,peak.1,hi,pack,ScalarExpr.read]
  | add x y hx hy | sub x y hx hy | mul x y hx hy | div x y hx hy
  | min x y _ hx hy | max x y _ hx hy =>
    simp only [ScalarExpr.peak,max_lt_iff] at peak
    refine (((hx r scope peak.1).seq (hy (R r (x.read e s)) scope peak.2)).seq
      (primitive _ ?_)).mono ?_
    · rfl
    · simp [ScalarExpr.cost]

theorem test_spec (x : Test d ext) (e : Env d) (s : Memory) (r : Reg)
    (scope : Scope e r) (peak : x.peak e s < 2^w) :
    Fragment (test x) (pack w s,r) (pack w s,{r with flag := x.read e s}) x.cost := by
  cases x with
  | lt a b | eq a b =>
    simp only [Test.peak,max_lt_iff] at peak
    apply ((nat_spec a e s r scope peak.1).seq
      (nat_spec b e s (N r (a.read e s)) scope peak.2)).seq
    apply primitive; rfl
  | below a b | equal a b =>
    simp only [Test.peak,max_lt_iff] at peak
    apply ((real_spec a e s r scope peak.1).seq
      (real_spec b e s (R r (a.read e s)) scope peak.2)).seq
    apply primitive; rfl

end
end RealRAM.Flat

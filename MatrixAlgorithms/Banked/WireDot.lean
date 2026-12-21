import RealRAM.WireBound
import MatrixAlgorithms.Banked.DotAgreement

namespace BitComplexity.Wire
open RealRAM
variable {n b : ℕ} {x y : Fin n → ℤ}

def integer (x : ℤ) : Q := ((x.toNat,(-x).toNat),0)
theorem integer_val (x : ℤ) : Q.val (integer x) = (x : ℚ) := by
  simp [Q.val,Q.num,Q.den,integer]
  exact_mod_cast (show (x.toNat : ℤ) - (-x).toNat = x by omega)

def array (b : ℕ) (x : Fin n → ℤ) : Table Q :=
  List.ofFn fun i => ((b,i.val),integer (x i))

def dotInput (x y : Fin n → ℤ) : Store :=
  ([((0,0),n)],array 1 x ++ array 2 y)

theorem found {k : Key} {v : Q} {l : Table Q} (h : (k,v) ∈ l)
    (u : ∀ a ∈ l, a.1 = k → a.2 = v) :
    lookup (Q.ofNat 0) k l = v := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨i,w⟩ := a
    rw [lookup]
    split
    next e => exact u (i,w) (by simp) e
    next e =>
      apply ih _ (fun a ha => u a (by simp [ha]))
      rcases List.mem_cons.mp h with h|h
      · exact (e (Prod.mk.inj h).1.symm).elim
      exact h

theorem dotLayout (x y : Fin n → ℤ) :
    (pairLayout 1 2 (by decide)).holds (RealRAM.Bit.input x y) (Rational.cast (decode (dotInput x y))) := by
  refine ⟨rfl,fun i => ?_,fun i => ?_⟩
  · have h : lookup (Q.ofNat 0) (1,i.val) (dotInput x y).2 = integer (x i) := by
      apply found
      · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      intro a ha k
      rcases List.mem_append.mp ha with h|h <;> obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      · have : j = i := Fin.ext (Prod.mk.inj k).2
        rw [this]
      simp at k
    change (Q.val (lookup _ _ _) : ℝ) = (x i : ℝ)
    rw [h,integer_val,Rat.cast_intCast]
  · have h : lookup (Q.ofNat 0) (2,i.val) (dotInput x y).2 = integer (y i) := by
      apply found
      · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      intro a ha k
      rcases List.mem_append.mp ha with h|h <;> obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      · simp at k
      have : j = i := Fin.ext (Prod.mk.inj k).2
      rw [this]
    change (Q.val (lookup _ _ _) : ℝ) = (y i : ℝ)
    rw [h,integer_val,Rat.cast_intCast]

def word (n : ℕ) := Nat.clog 2 (n+4)

theorem dotFields (hx : BitComplexity.IntegerDot.Small x b) (hy : BitComplexity.IntegerDot.Small y b) :
    Fields (dotInput x y) (word n) b := by
  have cap : n+4 ≤ 2^word n := Nat.le_pow_clog (by decide) _
  constructor
  · intro a ha
    simp [dotInput] at ha
    subst a
    dsimp
    omega
  intro a ha
  rcases List.mem_append.mp ha with h|h <;> obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  · have := hx i
    dsimp [integer]
    omega
  have := hy i
  dsimp [integer]
  omega

/-- Emit the selected scalar, charging extraction from the final dictionary. -/
def recover (b i : ℕ) : Arrow Store Q :=
  .lift (((Proc.const Store (b,i)).pair (Proc.snd _ _)).thenDo (.fetch (Q.ofNat 0)))

def genericDot := (recover 4 0).after (compiler (inner 1 2 4 false))
def dotBudget (n b : ℕ) := limit genericDot.proc.code (space (1+(n+n)) (word n) b)

theorem dotValue (x y : Fin n → ℤ) :
    Q.val (genericDot.eval (dotInput x y)) = (BitComplexity.IntegerDot.dot x y : ℚ) := by
  change (decode ((compiler (inner 1 2 4 false)).eval (dotInput x y))).scalar 4 0 = _
  rw [compiler_eq]
  exact (RealRAM.Bit.rational_dot _ (dotLayout x y)).1

theorem compiledDot (hx : BitComplexity.IntegerDot.Small x b) (hy : BitComplexity.IntegerDot.Small y b) :
    ∃ v l k, Certificate genericDot.proc.code (encode (dotInput x y)) (encode v) l k ∧
      k ≤ dotBudget n b ∧ Q.val v = (BitComplexity.IntegerDot.dot x y : ℚ) := by
  obtain ⟨l,k,c⟩ := certify genericDot.proc (dotInput x y)
  refine ⟨_,l,k,c,c.measured.trans (c.static _ ?_),dotValue x y⟩
  simpa [dotInput,array] using size (dotFields hx hy)

theorem twoMachines (hx : BitComplexity.IntegerDot.Small x b) (hy : BitComplexity.IntegerDot.Small y b) :
    ∃ v l k p q j, Certificate genericDot.proc.code (encode (dotInput x y)) (encode v) l k ∧
      k ≤ dotBudget n b ∧ BitComplexity.Bit.Computes (BitComplexity.Bit.stream (BitComplexity.Bit.pairs x y)) p q j ∧
      j ≤ 146 * BitComplexity.Bit.scale n b ∧ Q.val v = (BitComplexity.Bit.answer p q : ℚ) ∧
      BitComplexity.Bit.answer p q = BitComplexity.IntegerDot.dot x y := by
  obtain ⟨v,l,k,c,h,r⟩ := compiledDot hx hy
  obtain ⟨p,q,j,g,t,u⟩ := BitComplexity.Bit.tapeDot hx hy
  exact ⟨v,l,k,p,q,j,c,h,t,g,by rw [u,r],u⟩

end BitComplexity.Wire

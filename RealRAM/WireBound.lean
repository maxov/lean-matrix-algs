import RealRAM.WireCompiler
import BitComplexity.Certificate

namespace BitComplexity.Wire
open RealRAM

variable {X Y : Type} [Format X] [Format Y]

def compiler (p : Program) : Arrow Store Store :=
  (lower p (E := Unit) Fin.elim0).after ((Arrow.pure Store ()).pair (Arrow.id Store))

theorem compiler_eq (p : Program) (s : Store) :
    decode ((compiler p).eval s) = (Rational.execute p emptyEnv (decode s)).value := by
  have h := correct p (E := Unit) Fin.elim0 () s
  rw [show env (d := 0) Fin.elim0 () = emptyEnv from Subsingleton.elim _ _] at h
  exact h

/-- One finite-control program for all finite tables. The log counts
each copy, scan, arithmetic operation and control test, including loads
of unwritten cells and all handling of the scope stack. -/
theorem transfer (p : Program) (s : Store) :
    ∃ t l k, Certificate (compiler p).proc.code (encode s) (encode t) l k ∧
      decode t = (Rational.execute p emptyEnv (decode s)).value ∧
      Rational.cast (decode t) = (run p emptyEnv (Rational.cast (decode s))).value := by
  obtain ⟨l,k,h⟩ := certify (compiler p).proc s
  refine ⟨_,l,k,h,compiler_eq p s,?_⟩
  rw [compiler_eq,← Rational.agreement]
  rfl

theorem prod_size (x : X) (y : Y) :
    (encode (x,y)).length = (encode x).length + (encode y).length :=
  List.length_append

theorem table_size (l : List X) (c : ℕ) (h : ∀ a ∈ l, (encode a).length + 1 ≤ c) :
    (encode l).length ≤ l.length * c + 1 := by
  change (series l).length ≤ _
  induction l with
  | nil => simp [series]
  | cons x l ih =>
    have g := h x (by simp)
    have t := ih (fun a e => h a (by simp [e]))
    simp only [series,List.length_cons,List.length_append,Nat.succ_mul]
    omega

def Fields (s : Store) (w b : ℕ) : Prop :=
  (∀ a ∈ s.1, a.1.1 < 2^w ∧ a.1.2 < 2^w ∧ a.2 < 2^w) ∧
  (∀ a ∈ s.2, a.1.1 < 2^w ∧ a.1.2 < 2^w ∧
    a.2.1.1 < 2^b ∧ a.2.1.2 < 2^b ∧ a.2.2 < 2^b)

def space (slots w b : ℕ) := slots * (3*2^w + 3*2^b + 1) + 2

theorem size {s : Store} {w b : ℕ} (h : Fields s w b) :
    (encode s).length ≤ space (s.1.length+s.2.length) w b := by
  have hn := table_size s.1 (3*2^w+3*2^b+1) (by
    rintro ⟨⟨i,j⟩,v⟩ ha
    have := h.1 _ ha
    simp only [prod_size,unary_size] at *
    omega)
  have hq := table_size s.2 (3*2^w+3*2^b+1) (by
    rintro ⟨⟨i,j⟩,⟨u,v⟩,d⟩ ha
    have := h.2 _ ha
    simp only [prod_size,unary_size] at *
    omega)
  change (encode (s.1,s.2)).length ≤ _
  rw [prod_size,space,add_mul]
  omega

theorem priced {s : Store} {w b : ℕ} (h : Fields s w b) (p : Program) :
    ∃ t l k, decode t = (Rational.execute p emptyEnv (decode s)).value ∧
      Certificate (compiler p).proc.code (encode s) (encode t) l k ∧
      k ≤ limit (compiler p).proc.code (space (s.1.length+s.2.length) w b) ∧
      k ≤ (space (s.1.length+s.2.length) w b + 1)*10^l.length := by
  obtain ⟨t,l,k,c,r,_⟩ := transfer p s
  refine ⟨t,l,k,r,c,c.measured.trans (c.static _ (size h)),?_⟩
  exact c.measured.trans ((by have := growth c.run; omega :
    ticks l ≤ ((encode s).length+1)*10^l.length).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (size h) _)))

end BitComplexity.Wire

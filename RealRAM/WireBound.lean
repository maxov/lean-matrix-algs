import RealRAM.WireCompiler
import RealRAM.WireTape

namespace RealRAM.Wire

/-- H counts executed stack instructions, including unary loops.
Even without a bound on intermediate widths, one operation can at
most double the data stack (or push a single bit). -/
theorem growth {p d e l} (h : Run p d e l) :
    ticks l + e.length + 1 ≤ (d.length+1) * 10^l.length := by
  have combine {d e f : Word} {l r : Log}
      (a : ticks l + e.length + 1 ≤ (d.length+1)*10^l.length)
      (b : ticks r + f.length + 1 ≤ (e.length+1)*10^r.length) :
      ticks (l++r) + f.length + 1 ≤ (d.length+1)*10^(l++r).length := by
    rw [List.length_append,pow_add,← mul_assoc]
    have m := Nat.mul_le_mul_right (10^r.length) a
    have c := Nat.le_mul_of_pos_right (ticks l) (show 0 < 10^r.length by exact pow_pos (by decide) _)
    rw [show ticks l + e.length + 1 = ticks l + (e.length+1) by omega,add_mul] at m
    rw [show ticks (l++r) = ticks l + ticks r by simp [ticks]]
    omega
  induction h with
  | seq _ _ a b => exact combine a b
  | branch _ a =>
    simp [ticks,pow_succ,← mul_assoc,add_mul] at *
    omega
  | loop _ _ a b =>
    have := combine a b
    rw [List.cons_append,List.length_cons,List.length_cons,pow_succ,← mul_assoc]
    simp only [ticks,List.map_cons,List.sum_cons,add_mul] at *
    omega
  | push | stop | drop | dup | swap => simp [ticks]; omega
  | _ => simp [ticks]

variable {X Y : Type} [Format X] [Format Y]
/-- A concrete execution and its full scan log. Encoded input and
output are the machine interface. No auxiliary tapes need initialization. -/
structure Certificate (p : Op) (d e : Word) (l : Log) (k : ℕ) : Prop where
  run : Run p d e l
  machine : Steps (native p) (start d) (start e) k
  measured : k ≤ ticks l
  static : ∀ n, d.length ≤ n → ticks l ≤ limit p n

theorem certify {f : X → Y} (a : Proc f) (x : X) :
    ∃ l k, Certificate a.code (encode x) (encode (f x)) l k := by
  obtain ⟨l,h⟩ := a.runs x []
  simp only [List.append_nil] at h
  obtain ⟨k,b,t⟩ := simulate h.run
  exact ⟨l,k,h.run,execute_steps t,b,fun n g => by have := h.cost 0 n (by omega); omega⟩

def compiler (p : Program) : Arrow Store Store :=
  (lower p (E := Unit) Fin.elim0).after ((Arrow.pure Store ()).pair (Arrow.id Store))

theorem compiler_eq (p : Program) (s : Store) :
    decode ((compiler p).eval s) = (Rational.execute p emptyEnv (decode s)).value := by
  have h := correct p (E := Unit) Fin.elim0 () s
  rw [show env (d := 0) Fin.elim0 () = emptyEnv from Subsingleton.elim _ _] at h
  exact h

def compile (p : Program) := native (compiler p).proc.code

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

end RealRAM.Wire

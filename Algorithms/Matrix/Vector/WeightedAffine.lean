import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Vector.Kernel
import Algorithms.Machine.Algebraic.Literal

/-! A weighted affine combination of two columns, evaluated in one
pass. The coefficients are rational constants in the program. -/
noncomputable section
namespace MatrixAlgorithms.Kernel.WeightedAffine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n p q r z w : ℕ} {s t : D} {x y d : Vec n}

structure Form where
  a : ℚ
  b : ℚ
  c : ℚ

def Form.eval (f : Form) (x y d : ℝ) := (f.a*x+f.b*y+f.c)*d

def point : Block :=
  .seq (pair 6) <| .seq (.op (.alu .mul 8 ![12,8])) <|
  .seq (.op (.alu .mul 9 ![13,9])) <| .seq (.op (.alu .add 8 ![8,9])) <|
  .seq (.op (.alu .add 8 ![8,14])) <| .seq (loadAt 9 10 7 3)
    (.op (.alu .mul 8 ![8,9]))

theorem point_spec {i : ℕ} {u v k : ℝ} (f : Form) (idx : s.regs 3 = .inl i)
    (a : s.regs 12 = .inr (f.a : ℝ)) (b : s.regs 13 = .inr (f.b : ℝ))
    (c : s.regs 14 = .inr (f.c : ℝ)) (left : s.regs 6 = .inl p)
    (right : s.regs 5 = .inl q) (weight : s.regs 7 = .inl r)
    (hp : p+i < 2^w) (hq : q+i < 2^w) (hr : r+i < 2^w)
    (hx : s.mem (p+i) = .inr u) (hy : s.mem (q+i) = .inr v) (hd : s.mem (r+i) = .inr k) :
    ∃ t, Exec w point s t 11 ∧ t.regs 8 = .inr (f.eval u v k) ∧
      t.regs 3 = .inl i ∧ Keep s t ∧ t.mem = s.mem := by
  have read := pair_spec left right idx hp hq hx hy
  have step : ∃ t, Exec w point s t 11 ∧ t.regs 8 = .inr (f.eval u v k) := by
    unfold point
    refine ⟨_,read.seq <| thenDo 6 (exec_mul (x := (f.a : ℝ)) (y := u) ?_ rfl) <|
      thenDo 5 (exec_mul (x := (f.b : ℝ)) (y := v) ?_ rfl) <|
      thenDo 4 (exec_add (x := f.a*u) (y := f.b*v) rfl rfl) <|
      thenDo 3 (exec_add (x := f.a*u+f.b*v) (y := (f.c : ℝ)) rfl ?_) <|
      thenDo 1 (exec_loadFieldAt (a := r) (i := i) ?_ ?_ hr hd)
        (exec_mul (x := f.a*u+f.b*v+f.c) (y := k) rfl rfl),rfl⟩
    all_goals first | exact a | exact b | exact c | exact weight | exact idx
  obtain ⟨t,run,out⟩ := step
  have fr := Frame.scratch run.within {8,9,10} (by decide)
  refine ⟨t,run,out,(fr.reg 3 (by decide)).trans idx,?_,fr.mem_eq⟩
  intro j hj
  obtain ⟨_,ne8,ne9,ne10,_⟩ := protected_ne hj
  exact fr.reg j (by simp [ne8,ne9,ne10])

structure Input (s : D) (z : ℕ) (x y d : Vec n) : Prop extends Bounds s n where
  arrays : ∃ p q r, s.regs 6 = .inl p ∧ s.regs 5 = .inl q ∧ s.regs 7 = .inl r ∧
    p+n ≤ z ∧ q+n ≤ z ∧ r+n ≤ z ∧ Holds s p x ∧ Holds s q y ∧ Holds s r d

def write (f : Form) : Block :=
  .seq (.op (.const 12 (.rational f.a))) <| .seq (.op (.const 13 (.rational f.b))) <|
  .seq (.op (.const 14 (.rational f.c))) (update point)

theorem write_spec (f : Form) (h : Input s z x y d) (dst : s.regs 4 = .inl z)
    (fit : z+n < 2^w) :
    ∃ t, Exec w (write f) s t (n*16+6) ∧ Holds t z (fun i => f.eval (x i) (y i) (d i)) ∧
      t.regs 4 = .inl z ∧ Input t (z+n) x y d ∧ Outside s t z n := by
  obtain ⟨p,q,r,left,right,weight,hp,hq,hr,hx,hy,hd⟩ := h.arrays
  let a := s.set 12 (.inr (f.a : ℝ))
  let b := a.set 13 (.inr (f.b : ℝ))
  let u := b.set 14 (.inr (f.c : ℝ))
  have head : Bounds u n := ⟨h.one,h.len⟩
  obtain ⟨t,go,_,out,k,fr⟩ := update_spec (element := point) (b := 11)
    (v := fun i => f.eval (x i) (y i) (d i)) head dst (by omega : n < 2^w) fit.le rfl (by
      intro i v pref
      exact point_spec f pref.idx (pref.keep 12 (by decide)) (pref.keep 13 (by decide))
        (pref.keep 14 (by decide)) ((pref.keep 6 (by decide)).trans left)
        ((pref.keep 5 (by decide)).trans right) ((pref.keep 7 (by decide)).trans weight)
        (by omega) (by omega) (by omega) ((pref.rest _ (by omega)).trans (hx i))
        ((pref.rest _ (by omega)).trans (hy i)) ((pref.rest _ (by omega)).trans (hd i)))
  have load := (exec_rational (s := s) (dst := 12) w f.a).seq
    ((exec_rational (s := a) (dst := 13) w f.b).seq
      ((exec_rational (s := b) (dst := 14) w f.c).seq go))
  exact ⟨t,by rw [show n*16+6 = 1+(1+(1+(1+(n*16+2)))) by omega]; exact load,out,
    (k 4 (by decide)).trans dst,⟨⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩,
    p,q,r,(k 6 (by decide)).trans left,(k 5 (by decide)).trans right,
    (k 7 (by decide)).trans weight,by omega,by omega,by omega,
    fun i => (fr _ (by omega)).trans (hx i),fun i => (fr _ (by omega)).trans (hy i),
    fun i => (fr _ (by omega)).trans (hd i)⟩,fr⟩

end MatrixAlgorithms.Kernel.WeightedAffine

module
public import Algorithms.Machine.IntegerSearch.Clog
public import Algorithms.Machine.Algebraic.Order

/-! Count additions until a field threshold is reached. Aliasing the
increment with the running value implements doubling. The counter and
the returned power of two are words, so callers prove their bounds. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [LinearOrder K] {r w n : ℕ}
    {s : Data (ordered K) r} {arg one value inc count : Fin r} {x : K}

def countUntil (arg one value inc count : Fin r) : Code (ordered K) r :=
  .seq (.op (.const count (.word 0))) <|
    .loop (.test .lt ![value,arg]) <|
      .seq (.op (.alu .add value ![value,inc])) (.op (.alu .wordAdd count ![count,one]))

theorem countUntil_spec (f : ℕ → K) (input : s.regs arg = .inr x)
    (unit : s.regs one = .inl 1) (start : s.regs value = .inr (f 0))
    (step : ∀ i, ∀ d, Frame {count,value} ∅ s d → d.regs value = .inr (f i) →
      ∃ a, d.regs inc = .inr a ∧ f i + a = f (i+1))
    (cut : ∀ i, f i < x ↔ i < n) (fit : n < 2^w)
    (ne : count ≠ value) (a : arg ∉ ({count,value} : Set (Fin r)))
    (o : one ∉ ({count,value} : Set (Fin r))) :
    ∃ t, Exec w (countUntil arg one value inc count) s t (4*n+3) ∧
      t.regs count = .inl n ∧ t.regs value = .inr (f n) ∧ Frame {count,value} ∅ s t := by
  let I (i : ℕ) (d : Data (ordered K) r) :=
    d.regs count = .inl i ∧ d.regs value = .inr (f i) ∧ Frame {count,value} ∅ s d
  let body : Code (ordered K) r :=
    .seq (.op (.alu .add value ![value,inc])) (.op (.alu .wordAdd count ![count,one]))
  have run (i j : ℕ) (e : i+j = n) (d : Data (ordered K) r) (h : I i d) :
      ∃ t, Exec (M := ordered K) w (.loop (.test .lt ![value,arg]) body) d t (4*j+2) ∧ I n t := by
    have test := lt_eval w h.2.1 ((h.2.2.reg arg a).trans input)
    induction j generalizing i d with
    | zero =>
      simp only [Nat.add_zero] at e
      subst i
      exact ⟨d,.loop_exit (test.trans (by simp [cut])),h⟩
    | succ j ih =>
      have hi : i < n := by omega
      obtain ⟨b,hb,eq⟩ := step i d h.2.2 h.2.1
      have add := exec_add (w := w) (dst := value) h.2.1 hb
      rw [eq] at add
      have tick := exec_wordAdd (dst := count) (a := count) (b := one)
        (x := d.set value (.inr (f (i+1)))) (u := i) (v := 1)
        (by simp [Data.set,ne,h.1]) (by
          have hop : one ≠ value := by simp at o; exact o.2
          simpa [Data.set,hop] using (h.2.2.reg one o).trans unit)
        (by omega : i+1 < 2^w)
      have next : I (i+1) ((d.set value (.inr (f (i+1)))).set count (.inl (i+1))) :=
        ⟨by simp [Data.set],by simp [Data.set,ne.symm],
          (h.2.2.trans ((Frame.set ..).mono (by simp) le_rfl)).trans
            ((Frame.set ..).mono (by simp) le_rfl)⟩
      obtain ⟨t,rest,out⟩ := ih (i+1) (by omega) _ next
        (lt_eval w next.2.1 ((next.2.2.reg arg a).trans input))
      rw [show 4*(j+1)+2 = (1+1)+(4*j+2)+2 by omega]
      exact ⟨_,.loop_iter (test.trans (by simp [cut,hi])) (add.seq tick) rest,out⟩
  have initial : I 0 (s.set count (.inl 0)) :=
    ⟨by simp [Data.set],by simp [Data.set,ne.symm,start],(Frame.set ..).mono (by simp) le_rfl⟩
  obtain ⟨t,loop,out⟩ := run 0 _ (Nat.zero_add _) _ initial
  rw [show 4*n+3 = 1+(4*n+2) by omega]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).seq loop,out⟩

end RAMLib.Algebraic

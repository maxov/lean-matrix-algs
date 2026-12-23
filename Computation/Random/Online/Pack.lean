module
public import Computation.Random.Online.Batch
public import Computation.Algebraic.Arithmetic
public import Mathlib.Algebra.BigOperators.Fin

/-! Pack independent fair bits into a register on the live algebraic
machine. The low bit arrives first. Memory is untouched. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Flat Random
noncomputable section

def Source.coin (w : ℕ) (wide : 2^1 < 2^w) : Source := ⟨.word,w,1,wide⟩

namespace Pack
variable {r b w i pc H T : ℕ} {a : Fin 9 ↪ Fin r} {x z : Data r} {p : Program r}
    {v : Score (Exit r)}

abbrev Bits (b : ℕ) := Fin b → Fin 2

theorem append (t : Bits b) (i : Fin b) (zero : t i = 0) (bit : Fin 2) :
    (finFunctionFinEquiv (Function.update t i bit)).val =
      (finFunctionFinEquiv t).val + bit.val * 2^i.val := by
  have eq (j : Fin b) : (Function.update t i bit j).val * 2^j.val =
      (t j).val * 2^j.val + if j = i then bit.val * 2^i.val else 0 := by
    by_cases h : j = i
    · subst j; simp [zero]
    simp [h]
  simp only [finFunctionFinEquiv_apply,eq,Finset.sum_add_distrib]
  simp

def tick (a : Fin 9 ↪ Fin r) : CPU r :=
  .seq (.op (.alu .wordMul (a 5) ![a 5,a 6])) <|
  .seq (.op (.alu .wordAdd (a 4) ![a 4,a 5])) <|
  .seq (.op (.alu .wordAdd (a 6) ![a 6,a 6])) (.op (.alu .wordAdd (a 7) ![a 7,a 3]))

def reset (a : Fin 9 ↪ Fin r) : CPU r :=
  .seq (.op (.const (a 4) (.word 0))) <| .seq (.op (.const (a 6) (.word 1)))
    (.op (.const (a 7) (.word 0)))

def sample (a : Fin 9 ↪ Fin r) : Block r :=
  .seq (.cpu (reset a)) (.batch (belowLength (a 7) (a 8)) (a 5) (tick a))

structure Fixed (a : Fin 9 ↪ Fin r) (x z : Data r) : Prop where
  reg : ∀ j, j ≠ a 4 → j ≠ a 5 → j ≠ a 6 → j ≠ a 7 → z.regs j = x.regs j
  mem : z.mem = x.mem

structure Prefix (a : Fin 9 ↪ Fin r) (x : Data r) (i : ℕ) (t : Bits b) (z : Data r)
    : Prop extends Fixed a x z where
  le : i ≤ b
  zero : ∀ j : Fin b, i ≤ j.val → t j = 0
  value : z.regs (a 4) = .inl (finFunctionFinEquiv t).val
  power : z.regs (a 6) = .inl (2^i)
  idx : z.regs (a 7) = .inl i

theorem tick_spec (one : x.regs (a 3) = .inl 1) (fit : 2^b < 2^w)
    (i : Fin b) (t : Bits b) (h : Prefix a x i.val t z) (bit : Fin 2) :
    ∃ y, GenericRAM.ExecWithin w (tick a) (z.set (a 5) (.inl bit.val)) y 4 ∧
      Prefix a x (i.val+1) (Function.update t i bit) y := by
  have unit := (h.reg (a 3) (by simp) (by simp) (by simp) (by simp)).trans one
  have pow := (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt).trans_lt fit
  rw [pow_succ] at pow
  have count : b < 2^w := Nat.lt_two_pow_self.trans fit
  have bits : bit.val < 2 := bit.isLt
  have add := (finFunctionFinEquiv (Function.update t i bit)).isLt.trans fit
  have eq := append t i (h.zero i le_rfl) bit
  rw [eq] at add
  let u := z.set (a 5) (.inl bit.val)
  let d := u.set (a 5) (.inl (bit.val * 2^i.val))
  let e := d.set (a 4) (.inl ((finFunctionFinEquiv t).val + bit.val * 2^i.val))
  let f := e.set (a 6) (.inl (2^i.val + 2^i.val))
  have mul := exec_wordMul (s := u) (a := a 5) (b := a 6) (dst := a 5)
    (i := bit.val) (j := 2^i.val) (by simp [u,GenericRAM.Data.set]) (by simp [u,GenericRAM.Data.set,h.power])
    (by omega) (by omega) (by omega : bit.val * 2^i.val < 2^w)
  have acc := exec_wordAdd (x := d) (a := a 4) (b := a 5) (dst := a 4)
    (u := (finFunctionFinEquiv t).val) (v := bit.val * 2^i.val)
    (by simp [d,u,GenericRAM.Data.set,h.value]) (by simp [d,GenericRAM.Data.set]) add
  have dbl := exec_wordAdd (x := e) (a := a 6) (b := a 6) (dst := a 6)
    (u := 2^i.val) (v := 2^i.val) (by simp [e,d,u,GenericRAM.Data.set,h.power])
    (by simp [e,d,u,GenericRAM.Data.set,h.power]) (by omega : 2^i.val+2^i.val < 2^w)
  have inc := exec_wordAdd (x := f) (a := a 7) (b := a 3) (dst := a 7)
    (u := i.val) (v := 1) (by simp [f,e,d,u,GenericRAM.Data.set,h.idx])
    (by simp [f,e,d,u,GenericRAM.Data.set,unit]) (by omega : i.val+1 < 2^w)
  refine ⟨_,(mul.seq (acc.seq (dbl.seq inc))).within,⟨?_,h.mem⟩,i.isLt,?_,?_,?_,?_⟩
  · intro j a4 a5 a6 a7
    simpa [f,e,d,u,GenericRAM.Data.set,a4,a5,a6,a7] using h.reg j a4 a5 a6 a7
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i from Fin.ne_of_val_ne (by omega))]
    exact h.zero j (by omega)
  · simp [f,e,GenericRAM.Data.set,eq]
  · simp [f,GenericRAM.Data.set,pow_succ,mul_two]
  · simp [GenericRAM.Data.set]

def time (s : Source) (b : ℕ) := 3 + batchTime s 4 b

theorem reset_spec (wide : 2^1 < 2^w) :
    ∃ d, GenericRAM.Exec w (reset a) x d 3 ∧ Prefix a x 0 (fun _ : Fin b => 0) d := by
  refine ⟨_,thenDo 2 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 1 (exec_word (by omega : 1 < 2^w)) (exec_word (Nat.two_pow_pos w)),
    ⟨?_,rfl⟩,Nat.zero_le _,fun _ _ => rfl,?_,?_,?_⟩
  · intro j h4 _ h6 h7
    simp [GenericRAM.Data.set,h4,h6,h7]
  · simp [GenericRAM.Data.set]
  · simp [GenericRAM.Data.set]
  · simp [GenericRAM.Data.set]

theorem sample_spec {wide : 2^1 < 2^w}
    (place : Placed (Source.coin w wide) p pc (sample a))
    (one : x.regs (a 3) = .inl 1) (len : x.regs (a 8) = .inl b) (fit : 2^b < 2^w)
    (g : Fin (2^b) → ℝ)
    (done : ∀ u y, Fixed a x y → y.regs (a 4) = .inl u.val →
      Bound (step (Source.coin w wide) p) v (pc+(sample a).size,y) H T (g u)) :
    Bound (step (Source.coin w wide) p) v (pc,x) H (time (Source.coin w wide) b+T)
      (v.pay (time (Source.coin w wide) b) b + mean g) := by
  obtain ⟨d,resetRun,h⟩ := reset_spec (w := w) (a := a) (b := b) (x := x) wide
  have work := Bound.batch (H := H) (v := v) (k := 4) (T := T)
    place.right (Prefix (b := b) a x) (fun _ => 0) h (by
      intro i t z hz
      have pos : b < 2^w := Nat.lt_two_pow_self.trans fit
      exact wordLt_eval (hz.le.trans_lt pos) pos hz.idx
        ((hz.reg (a 8) (by simp) (by simp) (by simp) (by simp)).trans len))
    (fun i t z hz bit => tick_spec one fit i t hz bit)
    (fun t => g (finFunctionFinEquiv t)) (by
      intro t z hz
      simpa only [sample,Block.size,Nat.add_assoc] using
        done (finFunctionFinEquiv t) z hz.toFixed hz.value)
  rw [← mean_equiv finFunctionFinEquiv (g := g) (fun _ => rfl)]
  refine (Bound.cpu place.left resetRun.within work).mono le_rfl
    (by unfold time; omega) ?_
  rw [← add_assoc,← Score.pay_add,zero_add]
  exact le_rfl

end Pack
end
end RAMLib.Online

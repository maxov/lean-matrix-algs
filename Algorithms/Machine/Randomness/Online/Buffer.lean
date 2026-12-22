module
public import Algorithms.Machine.Randomness.Online.Batch
public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.Randomness.Sampling.Words.Layout

/-! Generate a table in a live algebraic RAM, preserving the caller's
other cells. Registers 0 through 5 of the supplied embedding hold
the cursor, length, base, unit, digit and address scratch. -/
@[expose] public section
namespace RAMLib.Online.Buffer
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Flat Random
noncomputable section

variable {r n p pc H T : ℕ} {s : Online.Source} {x z : Data r}
    {a : Fin 6 ↪ Fin r} {program : Program r} {v : Score (Exit r)}

def save (a : Fin 6 ↪ Fin r) : CPU r :=
  .seq (storeAt (a 4) (a 5) (a 2) (a 0)) (.op (.alu .wordAdd (a 0) ![a 0,a 3]))

def fill (a : Fin 6 ↪ Fin r) : Block r :=
  .batch (belowLength (a 0) (a 1)) (a 4) (save a)

structure Input (s : Online.Source) (a : Fin 6 ↪ Fin r) (p n : ℕ) (x : Data r) : Prop where
  room : p+n < 2^s.width
  idx : x.regs (a 0) = .inl 0
  len : x.regs (a 1) = .inl n
  base : x.regs (a 2) = .inl p
  one : x.regs (a 3) = .inl 1

structure Prefix (s : Online.Source) (a : Fin 6 ↪ Fin r) (p : ℕ) (x : Data r)
    (i : ℕ) (t : Fin n → s.Digit) (z : Data r) : Prop where
  le : i ≤ n
  idx : z.regs (a 0) = .inl i
  reg : ∀ j, j ≠ a 0 → j ≠ a 4 → j ≠ a 5 → z.regs j = x.regs j
  cells : ∀ j : Fin n, j.val < i → z.mem (p+j.val) = .inl (t j).val
  frame : ∀ u : ℕ, u < p ∨ p+i ≤ u → z.mem u = x.mem u

theorem Prefix.keep {i : ℕ} {t : Fin n → s.Digit} (h : Prefix s a p x i t z)
    (j : Fin 6) (ok : j = 1 ∨ j = 2 ∨ j = 3) : z.regs (a j) = x.regs (a j) := by
  rcases ok with rfl | rfl | rfl <;> apply h.reg <;> simp

theorem save_spec (h : Input s a p n x) (i : Fin n) (t : Fin n → s.Digit)
    (ok : Prefix s a p x i.val t z) (d : s.Digit) :
    ∃ y, GenericRAM.ExecWithin s.width (save a) (z.set (a 4) (.inl d.val)) y 3 ∧
      Prefix s a p x (i.val+1) (Function.update t i d) y := by
  have room := h.room
  let u := z.set (a 4) (.inl d.val)
  let b := (u.set (a 5) (.inl (p+i.val))).write (p+i.val) (.inl d.val)
  have store : GenericRAM.Exec s.width (storeAt (a 4) (a 5) (a 2) (a 0)) u b 2 :=
    exec_storeWordAt (by simpa [u,GenericRAM.Data.set] using (ok.keep 2 (by simp)).trans h.base)
      (by simpa [u,GenericRAM.Data.set] using ok.idx) (by omega) (by simp)
      (by simp [u,GenericRAM.Data.set]) (d.isLt.trans s.fits)
  have add := exec_wordAdd (x := b) (a := a 0) (b := a 3) (dst := a 0) (u := i.val) (v := 1)
    (by simpa [b,u,GenericRAM.Data.set,GenericRAM.Data.write] using ok.idx)
    (by simpa [b,u,GenericRAM.Data.set,GenericRAM.Data.write] using (ok.keep 3 (by simp)).trans h.one)
    (by omega : i.val+1 < 2^s.width)
  refine ⟨_,(store.seq add).within,i.isLt,by simp [GenericRAM.Data.set],?_,?_,?_⟩
  · intro j e f g
    simpa [b,u,GenericRAM.Data.set,GenericRAM.Data.write,e,f,g] using ok.reg j e f g
  · intro j hj
    by_cases eq : j = i
    · subst j; simp [b,u,GenericRAM.Data.set,GenericRAM.Data.write]
    simpa [b,u,GenericRAM.Data.set,GenericRAM.Data.write,eq,Fin.val_ne_of_ne eq] using
      ok.cells j (by omega)
  intro j hj
  have ne : j ≠ p+i.val := by omega
  simpa [b,u,GenericRAM.Data.set,GenericRAM.Data.write,ne] using ok.frame j (by omega)

theorem fill_spec {α : Type} [Fintype α] (L : Words.Layout n s.bits α)
    (h : Input s a p n x) (place : Placed s program pc (fill a))
    (f : α → ℝ) (done : ∀ t z, Prefix s a p x n t z →
      Bound (step s program) v (pc+(fill a).size,z) H T (f (L t))) :
    Bound (step s program) v (pc,x) H (batchTime s 3 n+T)
      (v.pay (batchTime s 3 n) n + mean f) := by
  rw [← mean_equiv L (f := fun t => f (L t)) (fun _ => rfl)]
  refine Bound.batch place (Prefix s a p x) (fun _ => 0)
    ⟨Nat.zero_le _,h.idx,fun _ _ _ _ => rfl,fun _ no => (Nat.not_lt_zero _ no).elim,
      fun _ _ => rfl⟩ ?_ (fun i t _ ok => save_spec h i t ok) _ done
  intro i t z hz
  have room := h.room
  have le := hz.le
  exact wordLt_eval (by omega) (by omega) hz.idx ((hz.keep 1 (by simp)).trans h.len)

def time (s : Online.Source) (n : ℕ) := batchTime s 3 n + 1

def Output {α : Type} (s : Online.Source) (a : Fin 6 ↪ Fin r) (p : ℕ) (x : Data r)
    (L : Words.Layout n s.bits α) (u : α) (y : Exit r) :=
  y.1 = .inl n ∧ Prefix s a p x n (L.symm u) y.2

theorem tail_contract {α : Type} [Fintype α] (L : Words.Layout n s.bits α)
    (h : Input s a p n x) (place : Placed s program pc (fill a))
    (stop : ∀ z : Data r, real.validMove s.width (z.regs (a 0)) = true →
      step s program (pc+(fill a).size,z) = .halt (z.regs (a 0),z)) :
    Contract (step s program) (pc,x) mean (Output s a p x L)
      (time s n) n (time s n) 0 := by
  let _ : Nonempty α := ⟨L (fun _ => 0)⟩
  refine ⟨mean_const _,fun v H f nn ok => ?_⟩
  have use := fill_spec (v := v) (H := H) (T := 1) L h place
    (fun i => v.pay 1 0 + f i) (by
      intro t z hz
      have le := h.room
      have valid : real.validMove s.width (z.regs (a 0)) = true := by
        rw [hz.idx]
        exact decide_eq_true (show n < 2^s.width by omega)
      exact Bound.halt (stop z valid) (nn _) (ok _ _ ⟨hz.idx,by simpa using hz⟩))
  rw [mean_add,mean_const,← add_assoc,← Score.pay_add,add_zero,add_comm _ (mean f)] at use
  simpa only [zero_mul,add_zero,time] using use

theorem contract {α : Type} [Fintype α] (L : Words.Layout n s.bits α)
    (h : Input s a p n x) (fit : (fill a).size < 2^s.width) :
    Contract (step s ((fill a).program (a 0))) (0,x) mean (Output s a p x L)
      (time s n) n (time s n) 0 := by
  apply tail_contract L h (Placed.top _ (a 0) fit)
  intro z valid
  rw [zero_add]
  exact (fill a).halt _ fit valid

end
end RAMLib.Online.Buffer

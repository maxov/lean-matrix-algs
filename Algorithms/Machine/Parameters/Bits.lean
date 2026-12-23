module
public import Algorithms.Machine.Parameters.Word
public import Algorithms.Machine.IntegerSearch.Clog
public import Algorithms.Foundations.Arithmetic.BitWidth

/-! Evaluate logarithms and powers in the parameter bank. -/
@[expose] public section
noncomputable section
namespace RAMLib
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Growth

theorem Growth.Polynomial.clog {α : Type} {s f : α → ℕ} (a : Polynomial s f) :
    Logarithmic s (fun x => Nat.clog 2 (f x)) := by
  obtain ⟨k,h⟩ := a
  exact ⟨k,fun x => Nat.clog_le_of_le_pow (h x)⟩

namespace Parameters
variable {α : Type} {p : ℕ} {E : Context α p} {f g : α → ℕ}

theorem log_time {s : α → ℕ} (a : Logarithmic s f) :
    ∃ k, ∀ x, f x ≤ time (s x) k := by
  obtain ⟨k,a⟩ := a
  exact ⟨k+1,fun x => (a x).trans
    ((Nat.mul_le_mul (const_le_time le_rfl) (bits_le_time (k := 1) (by decide))).trans
      (time_mul le_rfl))⟩

namespace Word

private theorem doubleLoop (a : Word E f) (h : Logarithmic E.size g)
    (loop : ∀ {r}, Fin r → Fin r → Fin r → Fin r → CPU r)
    (spec : ∀ {r} (i j c d : Fin r), i ∉ ({c,d} : Set _) → j ∉ ({c,d} : Set _) → c ≠ d →
      ∀ x w, 2^g x < 2^w → ∀ s : State r, s.regs i = .inl (f x) → s.regs j = .inl 1 →
      ∃ t, Exec w (loop i j c d) s t (4*g x+4) ∧ t.regs c = .inl (g x) ∧
        t.regs d = .inl (2^g x) ∧ Frame {c,d} ∅ s t)
    (power : Bool) : Word E (fun x => if power then 2^g x else g x) := by
  obtain ⟨k,hk⟩ := fits h.pow_two
  obtain ⟨l,hl⟩ := log_time ((h.mul 4).add (.const 5))
  refine ⟨h.pow_two.mono fun x => ?_,a.eval.binary (const 1).eval (k+l+3) ?_⟩
  · split
    · exact le_rfl
    exact Nat.lt_two_pow_self.le
  intro r b room
  let i : Fin r := ⟨b,by omega⟩
  let j : Fin r := ⟨b+1,by omega⟩
  let c : Fin r := ⟨b+2,by omega⟩
  let d : Fin r := ⟨b+3,by omega⟩
  refine ⟨.seq (loop i j c d) (.op (.copy i (if power then d else c))),?_⟩
  intro x w wide s hi hj
  have fit := hk x w ((width_mono (by omega : k ≤ k+l+3)).trans wide)
  obtain ⟨t,run,hc,hd,frame⟩ := spec i j c d (by simp [i,c,d])
    (by simp [j,c,d]) (by simp [c,d]) x w fit s hi hj
  have out : t.regs (if power then d else c) = .inl (if power then 2^g x else g x) := by
    split <;> assumption
  have ok : (if power then 2^g x else g x) < 2^w := by
    split
    · exact fit
    exact Nat.lt_two_pow_self.trans fit
  have keep : Keeps b s t := by
    refine ⟨funext fun z => frame.mem z (by simp),fun z hz => frame.reg z ?_⟩
    simp [Fin.ext_iff,c,d]; omega
  exact ⟨_,(run.seq (exec_copy (dst := i) out ok)).within.mono
    ((hl x).trans (time_mono (by omega))),by simp [Data.set,i],
    keep.trans (Keeps.set t i _)⟩

theorem clog (a : Word E f) : Word E (fun x => Nat.clog 2 (f x)) :=
  doubleLoop a a.poly.clog clog2
    (fun _ _ c d hi hj ne _ _ fit _ v u => clog2_spec c d v u fit ne hi hj) false

theorem pow_two (a : Word E f) (h : Logarithmic E.size f) : Word E (fun x => 2^f x) :=
  doubleLoop a h power2
    (fun _ _ c d hi hj ne _ _ fit _ v u => power2_spec c d v u fit ne hi hj) true

theorem bits (a : Word E f) : Word E (fun x => (f x).log2+1) := by
  simp only [log2_succ_eq_clog]
  exact (a.succ.max (const 2)).clog

theorem log2 (a : Word E f) : Word E (fun x => (f x).log2) := by
  simpa only [Nat.add_sub_cancel] using a.bits.sub (const 1)

end Word
end Parameters
end RAMLib

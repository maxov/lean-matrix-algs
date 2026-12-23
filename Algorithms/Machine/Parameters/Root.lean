module
public import Algorithms.Machine.Parameters.Bits
public import Algorithms.Machine.Parameters.Field
public import Algorithms.Machine.IntegerSearch.Rounded
public import Algorithms.Machine.Algebraic.Winner

/-! Evaluate an integer square root as an exact field parameter. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Growth
variable {α : Type} {p : ℕ} {E : Context α p} {f : α → ℕ}

theorem Word.sqrtCast (a : Word E f) : Field E (fun x => Nat.sqrt (f x)) := by
  have bound : Polynomial E.size (fun x => Nat.sqrt (f x)) :=
    a.poly.mono fun x => Nat.sqrt_le_self (f x)
  obtain ⟨k,hk⟩ := log_time ((((bound.add (.const 1)).clog).mul 11).add (.const 11))
  have input := a.cast
  unfold Field at *
  apply input.binary (Word.const 0).eval (k+7)
  intro r d room
  let u : Fin 7 ↪ Fin r := ⟨fun i => ⟨d+i.val,by omega⟩,
    fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : d+i.val = d+j.val))⟩
  refine ⟨.seq (IntegerSearch.sqrt u) (.op (.copy (u 0) (u 3))),?_⟩
  intro x w _ s hi _
  rw [Rat.cast_natCast] at hi ⊢
  obtain ⟨t,run,out⟩ := IntegerSearch.sqrt_spec (u := u) (s := s) (n := f x) w hi
  have fr := IntegerSearch.sqrt_frame run.within
  have keep : Keeps d s t := by
    refine ⟨fr.mem_eq,fun i lt => fr.reg i ?_⟩
    simp [u,Fin.ext_iff]; omega
  exact ⟨_,(run.seq (exec_realCopy (b := u 0) out)).within.mono
    ((hk x).trans (time_mono (by omega))), by simp [Data.set,u],keep.trans (Keeps.set t (u 0) _)⟩

theorem Word.castPowTwo (a : Word E f) (h : Logarithmic E.size f) :
    Field E (fun x => (2:ℚ)^f x) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (a.pow_two h).cast

end RAMLib.Parameters

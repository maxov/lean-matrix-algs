module

public import Algorithms.Machine.Randomness.Sampling.Sampler
import CslibFrontier.Foundations.Data.Nat.Log

/-! Instruction and word bounds through the final halt. -/

@[expose] public section

namespace RAMLib.Sampler
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

def volume (x : Input) := x.n + x.k + x.tape.length + 1

def cap (n k : ℕ) := 4*width n + k * (7*width n+9)+18

theorem paths (x : Input) :
    price x.n x.k x.tape + 1 ≤ cap x.n x.k ∧
      used x.n x.k x.tape * width x.n ≤ x.k * width x.n := by
  have count : used x.n x.k x.tape ≤ x.k := Tape.blocks_le _ _ _
  exact ⟨by unfold price cap; rw [Nat.add_assoc _ 17]; gcongr, Nat.mul_le_mul_right _ count⟩

theorem bound (x : Input) : price x.n x.k x.tape + 1 ≤ 26 * volume x := by
  have b := (Nat.lt_two_pow_self (n := width x.n)).trans_le (Nat.two_pow_clog_two_le x.n)
  have paid := x.enough
  apply (paths x).1.trans
  unfold cap volume
  rw [Nat.mul_add,mul_left_comm x.k]
  omega

theorem init {x : Input} {w : ℕ} (hw : Cslib.WordRAM.logWidth 6 (volume x) ≤ w) :
    ready w x (State.initList (M := real) (r := 12) (.inl 0) (enc.encode x)).data := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (volume x)
  have space := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.log 2 (volume x)+1+3 ≤ w by unfold Cslib.WordRAM.logWidth at hw; omega)
  rw [pow_add] at space
  have fit := Nat.two_pow_clog_two_le x.n
  unfold volume at *
  refine ⟨rfl,State.outputsSlice_initList (M := real) (r := 12) (.inl 0) _ rfl,by omega,?_,by omega⟩
  unfold width
  omega

theorem executes {x : Input} {w : ℕ} (hw : Cslib.WordRAM.logWidth 6 (volume x) ≤ w) :
    ExecutesSlice (M := real) w (program.program 10)
      (.initList (.inl 0) (enc.encode x)) (output.encode (answer x)) (price x.n x.k x.tape+1) := by
  obtain ⟨_,run,out,-⟩ := exact (init hw)
  exact out.halt run (lt_of_lt_of_le (by decide : program.size < 2^6)
    (Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right 6 (Nat.succ_pos _)).trans hw)))

theorem computes : Realizes program ready (slice 10 output) answer
    (fun x => price x.n x.k x.tape)
    (fun s t => ∃ x, OutputsSlice s.mem 0 (enc.encode x) ∧
      Frame (M := real) Set.univ {3+x.tape.length,3+x.tape.length+1} s t) := by
  intro w x s h
  obtain ⟨t,run,out,-,frame⟩ := exact h
  exact ⟨t,run.within,out,x,h.2.1,frame⟩

theorem work : UniformComputableInOLogWord enc output answer volume id :=
  computes.work (k := 6) (c := 26) (by decide) (by decide) (by decide)
    (fun _ _ hw _ => init hw) bound

/-- A large n affects word width but only its logarithm affects run time. -/
theorem time : UniformComputableInO enc output answer
    (fun x => (x.k+1)*(width x.n+1)) id
    (fun x w => Cslib.WordRAM.logWidth 6 (volume x) ≤ w) := by
  apply computes.workAt (c := 18) (by decide) (by decide) (fun _ _ hw _ => init hw)
  intro x
  apply (paths x).1.trans
  simp only [cap,id_eq,Nat.mul_add,Nat.add_mul,mul_one,one_mul,mul_left_comm x.k 7]
  omega

end
end RAMLib.Sampler

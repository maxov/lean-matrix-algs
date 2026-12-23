import Applications.Cut.Uniform.Trials.SampleSketch
import Applications.Cut.Uniform.Game.Work

/-! Extra calls for the exact dense route. A hit skips the entire
probe batch. The power routine also stops at the first hit. -/
namespace UniformCut.Game
open Sides RealCut Observed Work GraphAlgorithms.Electrical
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n m q w : ℕ} {T L : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}

local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def exactVolume (n m r : ℕ) :=
  n^3+m+6*r*(n^2+1)+72*r*n*n+m*(72*r)+72*r+1

def exactCost (n m r : ℕ) := Power.time n m (6*r)+1 + (Probe.time n m (72*r)+1)

variable (B : Tape.Engine G (Fin m ⊕ Fin q) T)
  (s : State n m q T) (d c : ℕ) (τ : ℝ) (z : Draw (Fin n))

local notation "r" => precision (List.length vs) d c
local notation "p" => MatchTurn.experiment (Fin n) (List.length vs) d c τ
local notation "plan" => B.plan s

theorem batch_pos (n d c : ℕ) : 0 < 72 * precision n d c :=
  Nat.mul_pos (by decide) ((bits_pos _).trans_le (precision_ge ..))

open Classical in
def Solves (w j : ℕ) : Prop :=
  if s.labels.isEmpty then j = 0
  else ∃ a b, j = a+b ∧
    ExecutesSlice (M := real) w (Power.program.program 14)
      (.initList (.inl 0) (Power.inputEnc.encode (Tape.request plan p z)))
      (Power.outputEnc.encode (List.ofFn (Tape.power plan ((p).start z) (Tape.used plan p z)),
        if Tape.Found plan p z then 1 else 0,Tape.used plan p z)) a ∧
    a ≤ Power.time n m (Tape.used plan p z)+1 ∧
    if Tape.Found plan p z then b = 0
    else ExecutesSlice (M := real) w (Probe.program.program 16)
      (.initList (.inl 0) (Probe.enc.encode (Tape.probeInput plan p z (batch_pos (List.length vs) d c))))
      (Dense.tableEnc.encode (Metered.samples (72*r) (Tape.sample plan p z))) b

theorem solves (wide : Cslib.WordRAM.logWidth 10 (exactVolume n m r) ≤ w) :
    ∃ j, Solves B s d c τ z w j ∧ j ≤ exactCost n m r := by
  classical
  unfold Solves
  split
  · exact ⟨0,rfl,Nat.zero_le _⟩
  have small (k) (le : k ≤ exactVolume n m r) : Cslib.WordRAM.logWidth 10 k ≤ w := by
    apply le_trans _ wide
    unfold Cslib.WordRAM.logWidth
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right le) _)
  obtain ⟨a,first,le⟩ := Tape.first_time plan p z (small _ (by
    change n^3+m+6*r*(n^2+1)+1 ≤ _
    unfold exactVolume; omega))
  have cost : a ≤ Power.time n m (6*r)+1 := by
    have count := (Power.count_spec (plan).valid.rateGraph ((p).start z) (p).steps).1
    rw [Tape.used_eq plan p z] at count
    exact le.trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ count) _) _)
  by_cases h : Tape.Found plan p z
  · exact ⟨a+0,⟨a,0,rfl,first,le,by rw [ite_eq_left h]⟩,Nat.add_le_add cost (Nat.zero_le _)⟩
  obtain ⟨b,get,bound⟩ := Tape.samples_time plan p z (batch_pos (List.length vs) d c) (small _ (by
    change n^3+m+72*r*n*n+m*(72*r)+72*r+1 ≤ _
    unfold exactVolume; omega))
  exact ⟨a+b,⟨a,b,rfl,first,le,by rw [ite_eq_right h]; exact get⟩,Nat.add_le_add cost bound⟩

end
end UniformCut.Game

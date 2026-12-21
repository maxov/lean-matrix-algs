module

public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Probability.BitString
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-! A fixed supply of fair bits for deterministic algorithms. The sampler writes
one word per bit, leaving the input length in place. -/

@[expose] public section

namespace RAMLib.Tape
open Cslib Cslib.WordRAM

def generate : Code .standard 7 :=
  .seq (.op (.const 1 1)) <| .seq (.op (.copy 2 1)) <| .seq (.op (.load 3 0)) <|
    sampleBits 0 1 2 3 4 5 6

def bits (n : ℕ) (d : Data 7) := List.ofFn (bitsAt d.mem 1 n)

def observe (n : ℕ) : RandCfg 7 → List Bool
  | .halted _ d => bits n d
  | _ => []

variable {w n : ℕ} {x : Data 7}

def filled (x : Data 7) (n : ℕ) (y : Data 7) : Prop :=
  y.regs 0 = 0 ∧ y.mem 0 = x.mem 0 ∧ (∀ i : Fin n,
    y.mem (1+i.val) = (bitsAt y.mem 1 n i).toNat) ∧ ∀ j, n < j → y.mem j = x.mem j

theorem generates (zero : x.regs 0 = 0) (len : x.mem 0 = n) (fit : Fits w (1+n)) :
    ExecRandLaw w generate x (filled x n) (6*n+6) n (bits n) (BitString.uniformList n) := by
  have one : Fits w 1 := Nat.lt_of_le_of_lt (Nat.le_add_right 1 n) fit
  let z := ((x.set 1 1).set 2 1).set 3 n
  have setup : ExecWithin (B := .standard) w (.op (.load 3 0)) ((x.set 1 1).set 2 1) z 1 := by
    unfold z
    convert ExecWithin.load using 2
    simp [Data.set,zero,len]
  have h := sampleBits_law (r := 7) (zero := 0) (one := 1) (baseReg := 2) (nReg := 3)
    (cnt := 4) (val := 5) (addr := 6) (x := z) (by decide) one fit
    (by exact zero) rfl rfl
    (hn := rfl)
  have start : ExecRandLaw w generate x _ _ _ _ _ :=
    .seq_det (.const one) (.seq_det .copy (.seq_det setup (h.map List.ofFn)))
  refine start.mono ?_ (by omega) le_rfl
  rintro y ⟨hbits,frame,regs⟩
  refine ⟨(regs 0 (by decide) (by decide) (by decide)).trans zero,
    frame 0 (by omega),?_,fun j hj => frame j (by omega)⟩
  intro i
  have := hbits i i.isLt
  rcases (show y.mem (1 + i.val) = 0 ∨ y.mem (1 + i.val) = 1 by omega) with e|e <;>
    simp [bitsAt,e]

theorem supply (zero : x.regs 0 = 0) (len : x.mem 0 = n) (fit : Fits w (1+n)) :
    let run := runRand w (generate.program 0) (6*n+7) (.running ⟨0,x⟩)
    run.IsQueryBounded n ∧ OracleComp.QueriesSatisfy (· = 1) run ∧
    (∀ cfg ∈ run.support, ∃ y, cfg = .halted 0 y ∧ filled x n y) ∧
    run.eval.map (observe n) = BitString.uniformList n := by
  intro run
  have h := generates zero len fit
  obtain ⟨-,count,post,law⟩ := h.program 0 (T' := 6*n+7) le_rfl (observe n) (fun _ _ => rfl)
  refine ⟨count,?_,?_,law⟩
  · obtain ⟨m,hm,-,hs,-⟩ := h
    unfold run
    rw [hm.runRand_program 0 (fun z hz => Nat.succ_le_succ (hs z hz).2),
      OracleComp.queriesSatisfy_map_iff]
    obtain ⟨_,_,first,rest,rfl⟩ := Cslib.Program.ExecRand.seq_inv hm
    have eq := first.unique (Exec.const (Nat.lt_of_le_of_lt (Nat.le_add_right 1 n) fit)).execRand
    rw [eq] at rest ⊢
    rw [pure_bind, bind_pure_comp, OracleComp.queriesSatisfy_map_iff]
    have sub := rest (x.set 1 1,1) (by simp)
    exact ExecRand.queriesSatisfy_eq_of_usesRandSrc sub (s := 1) rfl (by decide) (by decide)
  · intro cfg hc
    obtain ⟨y,e,hy⟩ := post cfg hc
    exact ⟨_,by rw [e,hy.1],hy⟩

/-- No decision on bounded fair bits, including a test of the result and
elapsed time together, has probability exactly one third. -/
theorem no_third {α : Type*} (n : ℕ) (f : List Bool → α) (event : Set α) :
    (((BitString.uniformList n).map f).toOuterMeasure event).toReal ≠ 1/3 := by
  classical
  rw [BitString.toOuterMeasure_map_uniformList_toReal]
  generalize Finset.card _ = m
  intro h
  have e : (2:ℝ)^n = 3*m := by
    rw [div_eq_div_iff (by positivity) (by norm_num)] at h
    linarith
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ 2^n from ⟨m,by exact_mod_cast e⟩))

end RAMLib.Tape

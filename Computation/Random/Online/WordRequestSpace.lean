module
public import Computation.Random.Online.AddressSpace
import CslibFrontier.Tactic.SuppCases

/-! Exact private scratch for a single uniform word request. This also
applies to the one-bit requests used in the congestion hierarchy. -/
@[expose] public section
namespace RAMLib.Online
open Cslib WordRAM
noncomputable section
variable {w b i : ℕ}

namespace WordSpace
private abbrev source := (Words.generate .word).program 0

private def Clear (w i : ℕ) (c : RandCfg 11) :=
  ∀ T z, z ∈ (runRand w source T c).support → ∀ y, data z = some y → y.mem i = 0

private theorem Clear.step {x : State 11} (now : x.data.mem i = 0)
    (later : ∀ z ∈ (stepRand w source (.running x)).support, Clear w i z) :
    Clear w i (.running x) := by
  intro T z hz y hy
  cases T with
  | zero =>
    rw [runRand_zero] at hz
    supp_cases hz
    cases hy
    exact now
  | succ T =>
    rw [runRand_succ] at hz
    supp_cases hz with ⟨d,hd,rest⟩
    exact later d hd T z rest y hy

private theorem Clear.next {x y : State 11} (now : x.data.mem i = 0)
    (e : WordRAM.step w source x = .next y) (later : Clear w i (.running y)) :
    Clear w i (.running x) := by
  apply Clear.step now
  intro z hz
  rw [stepRand_of_step_eq_next e] at hz
  supp_cases hz
  exact later

private theorem Clear.halt {x : State 11} (now : x.data.mem i = 0)
    (e : WordRAM.step w source x = .halt 0) : Clear w i (.running x) := by
  apply Clear.step now
  intro z hz
  rw [stepRand_of_step_eq_halt e] at hz
  supp_cases hz
  intro t q hq y hy
  rw [runRand_halted] at hq
  supp_cases hq
  cases hy
  exact now

private theorem word_clear (wide : 2^b < 2^w) (hi : i ≠ 0) :
    Clear w i (.running ⟨0,Words.start 0 1 b⟩) := by
  let a := Words.start 0 1 b
  have one : Fits w 1 := Nat.one_le_two_pow.trans_lt wide
  apply Clear.next (y := ⟨2,a⟩) rfl rfl
  apply Clear.step rfl
  intro z hz
  have fit : Fits w (a.regs 5) := (Nat.sub_le (2^b) 1).trans_lt wide
  rw [stepRand_rand_of_fits (dst := 6) (src := 5) rfl fit] at hz
  supp_cases hz with ⟨j,_,rfl⟩
  let d := a.set 6 j.val
  let e := (d.set 10 0).write 0 j.val
  let f := e.set 9 1
  have high : e.mem i = 0 := Function.update_of_ne hi _ _
  apply Clear.next (y := ⟨4,d.set 10 0⟩) rfl
  · apply step_op (o := .bin .add 10 2 9) rfl
    exact Data.put_of_fits (x := d) (i := 10) (v := 0) (one.of_le (by decide))
  apply Clear.next (y := ⟨5,e⟩) rfl rfl
  apply Clear.next (y := ⟨6,f⟩) high
  · apply step_op (o := .bin .add 9 9 1) rfl
    exact Data.put_of_fits (x := e) (i := 9) one
  apply Clear.next (y := ⟨0,f⟩) high rfl
  apply Clear.next (y := ⟨1,f⟩) high rfl
  apply Clear.next (y := ⟨7,f⟩) high rfl
  exact Clear.halt high rfl

theorem word_request (wide : 2^b < 2^w) (t : ℕ) {z : RandCfg 11} {y : Data 11}
    (h : z ∈ (runRand w ((Words.generate .word).program 0) t
      (.running ⟨0,Words.start 0 1 b⟩)).support) (e : data z = some y) :
    Changed (Words.start 0 1 b) y 1 := by
  refine ⟨{0},by simp,fun j hj => ?_⟩
  exact word_clear wide (by simpa using hj : j ≠ 0) t z h y e

end WordSpace

theorem Workspace.of_word_space {r t cells : ℕ} {wide : 2^b < 2^w}
    {p : Flat.Program r} {x : Flat.State r}
    (main : Flat.Space ⟨.word,w,b,wide⟩ p x t cells) :
    Workspace ⟨.word,w,b,wide⟩ p x t (cells+1) :=
  ⟨_,1,le_rfl,main,fun j _ _ h _ e => WordSpace.word_request wide j h e⟩

theorem workspace_word {r : ℕ} (wide : 2^b < 2^w) (p : Flat.Program r)
    (x : Flat.State r) (fuel : ℕ) :
    Workspace ⟨.word,w,b,wide⟩ p x fuel (min fuel (2^w)+1) :=
  Workspace.of_word_space (Flat.space_min ⟨.word,w,b,wide⟩ p x fuel)

end
end RAMLib.Online

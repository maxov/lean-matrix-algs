import Applications.Discrepancy.Rounding.Halving.Advance

/-! The two nested loops have a path bound of eleven instructions
per level, fifteen per actual candidate test and two for exit. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

theorem loop_spec (h : Lane s B k v ls.length p 0 0)
    (raw : OutputsSlice s.mem p (rows ls)) (space : p+(rows ls).length < 2^w)
    (idx : k+ls.length < 2^w) :
    let r := scan B v k ls
    ∃ t, ExecWithin w loop s t (loopTime r) ∧ Found t w r.answer := by
  induction ls generalizing k s p with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at idx
    exact ⟨_,(success w h).2.within,found h idx (Nat.two_pow_pos w)⟩
  | cons l ls ih =>
    rw [row,outputsSlice_cons] at raw
    rw [row,List.length_cons,List.length_append,cells_length] at space
    rw [List.length_cons] at h idx
    have len : ls.length+1 < 2^w := by omega
    have start := belowLength_eval len (Nat.zero_le _) h.zero h.levels
    rw [decide_eq_true (Nat.succ_pos _)] at start
    obtain ⟨left,right⟩ := splitCells raw.2
    rw [cells_length] at right
    obtain ⟨a,step,g,mem⟩ := take_spec (w := w) h raw.1 left (by omega)
    let f := passes B k v
    let u := used f l
    have upper := used_le (passes B k v) l
    cases eq : l.find? f with
    | some x =>
      simp only [show l.find? (passes B k v) = some x from eq,Option.isSome_some,ite_true] at g
      obtain ⟨next,exit⟩ := success w g
      simp only [scan,show l.find? (passes B k v) = some x from eq,Option.isSome_some,ite_true]
      rw [show loopTime ⟨(k,u),1,u⟩ = ((2+testTime u)+5)+2+2 by dsimp only [loopTime,testTime]; omega]
      exact ⟨_,.loop_iter (T₁ := 2+testTime u+5) (T₂ := 2) start (step.seq next) exit.within,found g (by omega) (by omega)⟩
    | none =>
      have miss : l.find? (passes B k v) = none := eq
      simp only [miss,Option.isSome_none,Bool.false_eq_true,ite_false,used_all miss] at g
      obtain ⟨b,go,z,rest⟩ := advance_spec g len (by omega)
      obtain ⟨t,exec,out⟩ := ih z (by rw [rest,mem]; exact right) (by omega) (by omega)
      simp only [scan,miss,Option.isSome_none,Bool.false_eq_true,ite_false]
      let r := scan B v (k+1) ls
      rw [show loopTime ⟨r.answer,r.levels+1,u+r.tests⟩ =
        ((2+testTime u)+5)+loopTime r+2 by dsimp only [loopTime,testTime]; omega]
      exact ⟨_,.loop_iter start (step.seq go.within) exec,out⟩

end
end MatrixDiscrepancy.StepCount.Halving

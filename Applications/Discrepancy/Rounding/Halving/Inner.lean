import Applications.Discrepancy.Rounding.Halving.Accept

/-! The memory cursor stops after the first passing pair. The
unread tail of a successful level contributes no test cost. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

def testTime (m : ℕ) := 15*m+2

theorem inner_spec (h : Lane s B k v n p j l.length)
    (raw : OutputsSlice s.mem p (cells l)) (space : p+2*l.length < 2^w)
    (idx : j+l.length < 2^w) :
    let f := passes B k v
    let u := used f l
    ∃ t, ExecWithin w inner s t (testTime u) ∧
      Lane t B k v (if (l.find? f).isSome then 0 else n) (p+2*u) (j+u) 0 ∧
      t.mem = s.mem := by
  induction l generalizing s p j with
  | nil =>
    simp only [List.find?_nil,Option.isSome_none,Bool.false_eq_true,ite_false,used,mul_zero,
      Nat.add_zero,testTime,zero_add]
    exact ⟨_,(stop w h).within,h,rfl⟩
  | cons a l ih =>
    obtain ⟨b,x⟩ := a
    rw [cons,outputsSlice_cons,outputsSlice_cons] at raw
    rw [List.length_cons] at h space idx
    have fit : l.length+1 < 2^w := by omega
    have go := (belowLength_eval fit (Nat.zero_le _) h.zero h.todo).trans
      (show some (decide (0 < l.length+1)) = some true by simp)
    obtain ⟨a,read,r,bit,f⟩ := check_spec (w := w) h raw.1 raw.2.1 (by omega) (by omega)
    obtain ⟨t,run,g,mem⟩ := finish_spec r fit bit
    have same := mem.trans f
    cases eq : passes B k v (b,x) with
    | true =>
      simp only [eq,ite_true] at g
      simp only [used,eq,ite_true,List.find?_cons,Option.isSome_some,mul_one]
      exact ⟨_,.loop_iter (T₁ := 9+4) (T₂ := 2) go (read.within.seq run) (stop w g).within,g,same⟩
    | false =>
      simp only [eq,Bool.false_eq_true,ite_false] at g
      obtain ⟨u,later,last,rest⟩ := ih g (by rw [same]; exact raw.2.2) (by omega) (by omega)
      simp only [used,eq,Bool.false_eq_true,ite_false,List.find?_cons]
      let c := used (passes B k v) l
      rw [show testTime (c+1) = (9+4)+testTime c+2 by unfold testTime; omega,
        show p+2*(c+1) = p+2+2*c by omega,show j+(c+1) = j+1+c by omega]
      exact ⟨_,.loop_iter go (read.within.seq run) later,last,rest.trans same⟩

end
end MatrixDiscrepancy.StepCount.Halving

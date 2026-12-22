import Algorithms.Matrix.Vector.WeightedAffine

/-! Evaluate a fixed list of weighted affine forms on three input columns.
Results are consecutive rows. The cursor ends just past the last row. -/
noncomputable section
namespace MatrixAlgorithms.Kernel.WeightedAffine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n p q r z w : ℕ} {s t : D} {x y d : Vec n}

def rows : List Form → Block
  | [] => .skip
  | f :: fs => .seq (write f) <| .seq (.op (.alu .wordAdd 4 ![4,2])) (rows fs)

theorem rows_spec (fs : List Form) (h : Input s z x y d) (dst : s.regs 4 = .inl z)
    (fit : z+fs.length*n < 2^w) :
    ∃ t, ExecWithin w (rows fs) s t (fs.length*(n*16+7)) ∧
      t.regs 4 = .inl (z+fs.length*n) ∧ Outside s t z (fs.length*n) ∧
      ∀ j : Fin fs.length, Holds t (z+j.val*n)
        (fun i => (fs.get j).eval (x i) (y i) (d i)) := by
  induction fs generalizing s z with
  | nil =>
    refine ⟨s,⟨0,by simp,.skip⟩,by simpa using dst,fun _ _ => rfl,?_⟩
    exact fun j => Fin.elim0 j
  | cons f fs ih =>
    rw [List.length_cons,Nat.succ_mul] at fit
    obtain ⟨u,go,out,ptr,inp,fr⟩ := write_spec f h dst (by omega : z+n < 2^w)
    have next := exec_wordAdd (dst := 4) ptr inp.len (by omega : z+n < 2^w)
    let v := u.set 4 (.inl (z+n))
    have ready : Input v (z+n) x y d := by
      obtain ⟨p,q,r,a,b,c,rest⟩ := inp.arrays
      exact ⟨⟨inp.one,inp.len⟩,p,q,r,a,b,c,rest⟩
    obtain ⟨t,run,stop,safe,vals⟩ := ih ready rfl (by omega)
    refine ⟨t,(go.within.seq (next.within.seq run)).mono ?_,?_,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]; omega
    · rw [List.length_cons,Nat.succ_mul,show z+(fs.length*n+n) = z+n+fs.length*n by omega]
      exact stop
    · intro i hi
      rw [List.length_cons,Nat.succ_mul] at hi
      exact (safe i (by omega)).trans (fr i (by omega))
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,List.get_cons_zero]
      exact fun i => (safe _ (.inl (by omega))).trans (out i)
    | succ j =>
      rw [Fin.val_succ,Nat.succ_mul,show z+(j.val*n+n) = z+n+j.val*n by omega]
      exact vals j

end MatrixAlgorithms.Kernel.WeightedAffine

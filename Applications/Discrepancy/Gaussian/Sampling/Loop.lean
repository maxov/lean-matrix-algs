import Applications.Discrepancy.Gaussian.Sampling.Step

/-! Enumerate the actual n+1 interpolation points, reusing the
same two work matrices for every determinant. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

structure Prefix (w : ℕ) (A : Table n) (i : ℕ) (s : X) : Prop where
  head : Header s n
  idx : s.regs 44 = .inl i
  data : Stored s w 2 (imag n) A
  pair : ∀ j : Fin (n+1), j.val < i →
    s.mem (realBase n+j.val) = .inr (samples A)[j.val].1 ∧
    s.mem (imagBase n+j.val) = .inr (samples A)[j.val].2

def loop : Prog := .loop (belowLength 44 33) (.seq sample put)
def cost (n : ℕ) := (n+1)*(sampleCost n+5+2)+2

theorem step_spec (h : Prefix w A i s) (fit : endPtr n < 2^w) (lt : i < n+1) :
    ∃ t, ExecWithin w (.seq sample put) s t (sampleCost n+5) ∧ Prefix w A (i+1) t := by
  let c : Fin (n+1) := ⟨i,lt⟩
  obtain ⟨a,run,x,g,idx,f⟩ := sample_spec (c := c) h.head fit h.data h.idx
  obtain ⟨t,write,head,inc,u,v,k⟩ := put_spec (c := c) g fit idx x
  have off : imagBase n = realBase n+(n+1)+1 := rfl
  have prev (j : ℕ) (lo : j < realBase n+i) :
      t.mem j = s.mem j :=
    (k j (by change j ≠ realBase n+i; omega) (by change j ≠ imagBase n+i; omega)).trans
      (f _ (by unfold start; omega))
  have sep : imag n+n*n ≤ realBase n := by unfold realBase first work; omega
  refine ⟨_,run.seq write.within,head,inc,⟨⟨h.data.re.fit,?_⟩,⟨h.data.im.fit,?_⟩⟩,?_⟩
  · intro j
    unfold imag at sep
    exact (prev _ (by omega)).trans (h.data.re.cell j)
  · intro j
    exact (prev _ (by omega)).trans (h.data.im.cell j)
  · intro j hj
    by_cases e : j = c
    · subst j; exact ⟨u,v⟩
    have small : j.val < i := by
      have ne : j.val ≠ i := fun eq => e (Fin.ext eq)
      omega
    obtain ⟨re,im⟩ := h.pair j small
    have lt' : j.val < c.val := small
    exact ⟨(prev _ (by omega)).trans re,
      (k _ (by omega) (by omega)).trans ((f _ (by unfold start; omega)).trans im)⟩

theorem loop_spec (h : Header s n) (idx : s.regs 44 = .inl 0)
    (mat : Stored s w 2 (imag n) A) (fit : endPtr n < 2^w) :
    ∃ t, ExecWithin w loop s t (cost n) ∧ Prefix w A (n+1) t := by
  have bound : n+1 < 2^w := by unfold endPtr dstIm dstRe srcIm start at fit; omega
  exact scan 44 33 bound (Prefix w A) (fun _ _ g => ⟨g.idx,g.head.len⟩)
    ⟨h,idx,mat,fun _ h => False.elim (by omega)⟩
    (fun _ _ g lt => step_spec g fit lt)

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling

import Applications.Discrepancy.Gaussian.Determinant.Data

/-! A single offset serves both component arrays. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def readPair (l h off : Fin 48) : Prog := .seq (loadAt l 15 4 off) (loadAt h 15 5 off)

theorem read_spec {l h off : Fin 48} {i j : Fin n}
    (args : Args s p q r u n) (data : Stored s w p q A)
    (idx : s.regs off = .inl (i.val*n+j.val))
    (ok : l ≠ 5 ∧ l ≠ off ∧ l ≠ 15 ∧ l ≠ h ∧ off ≠ 15) :
    ∃ t, Exec w (readPair l h off) s t 4 ∧ Pair t l h (A i j) ∧ Frame {l,h,15} ∅ s t := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ok
  have lt : i.val*n+j.val < n*n := by rw [add_comm,mul_comm i.val]; exact offset_lt i j
  have addr : i.val*n+j.val = (finProdFinEquiv (i,j)).val := by
    rw [add_comm,mul_comm i.val]; rfl
  have x : s.mem (p+(i.val*n+j.val)) = .inr (A i j).1 := by
    rw [addr,data.re.cell,flat_apply]; rfl
  have y : s.mem (q+(i.val*n+j.val)) = .inr (A i j).2 := by
    rw [addr,data.im.cell,flat_apply]; rfl
  have real := exec_loadFieldAt (w := w) (dst := l) (tmp := 15)
    args.re idx ((Nat.add_lt_add_left lt _).trans data.re.fit) x
  have aux : ∃ t, Exec w (readPair l h off) s t 4 ∧ Pair t l h (A i j) :=
    ⟨_,real.seq (exec_loadFieldAt (a := q) (i := i.val*n+j.val)
      (by simp [Data.set,h₁.symm,args.im]) (by simp [Data.set,h₂.symm,h₅,idx])
      ((Nat.add_lt_add_left lt _).trans data.im.fit) y),by simp [Pair,Data.set,h₃,h₄]⟩
  obtain ⟨_,run,out⟩ := aux
  refine ⟨_,run,out,Frame.scratch run.within _ ?_⟩
  simp [readPair,loadAt,Frame.destination]

end
end MatrixDiscrepancy.Gaussian.Exact.RAM

import Applications.Discrepancy.Gaussian.Determinant.Indices

/-! The multiplier is the entry in column zero divided by the pivot.
Both loads for the trailing submatrix share the same column register. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def loadCol (row : Fin 48) : Prog :=
  .seq (.op (.alu .wordAdd 14 ![row,24])) (readPair 10 11 14)

theorem loadCol_spec {row : Fin 48} {i j : Fin n} (g : Args s p q r u n) (mat : Stored s w p q A)
    (base : s.regs row = .inl (i.val*n)) (col : s.regs 24 = .inl j.val) :
    ∃ t, Exec w (loadCol row) s t 5 ∧ Pair t 10 11 (A i j) ∧ Frame {10,11,14,15} ∅ s t := by
  have off : i.val*n+j.val < n*n := by rw [add_comm,mul_comm i.val]; exact offset_lt i j
  have addr := exec_wordAdd (dst := 14) (w := w) base col
    (off.trans ((Nat.le_add_left ..).trans_lt mat.re.fit))
  let a := s.set 14 (.inl (i.val*n+j.val))
  have st : Stable s a := fun l h => Function.update_of_ne (by omega : l ≠ 14) _ _
  obtain ⟨t,read,out,_⟩ := read_spec (l := 10) (h := 11) (off := 14) (i := i) (j := j)
    (g.keep st) (mat.keep rfl) rfl (by decide)
  have e : Exec w (loadCol row) s t 5 := addr.seq read
  exact ⟨_,e,out,Frame.scratch e.within _ rfl⟩

def multiplier : Prog := .seq (readPair 8 9 23) quotient

theorem multiplier_spec {i : Fin (n+1)} (h : Stage s p q r u B c) (mat : Stored s w p q B)
    (row : s.regs 23 = .inl (i.val*(n+1))) :
    ∃ t, Exec w multiplier s t 16 ∧ Pair t 8 9 (div (B i 0) (B c 0)) ∧
      Frame {l : Fin 48 | 8 ≤ l ∧ l ≤ 17} ∅ s t := by
  obtain ⟨a,rd,val,f⟩ := read_spec (l := 8) (h := 9) (off := 23) (i := i) (j := 0)
    h.args mat row (by decide)
  obtain ⟨t,run,out,_⟩ := quotient_spec w val (h.pivot.keep f (by decide) (by decide)) h.ne
  have go : Exec w multiplier s t 16 := rd.seq run
  exact ⟨_,go,out,Frame.scratch go.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM

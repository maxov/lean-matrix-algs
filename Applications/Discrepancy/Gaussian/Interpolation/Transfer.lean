import Applications.Discrepancy.Gaussian.Interpolation.Result

/-! Copy both vectors, including their two length words, to the
addresses expected by the paired solve. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
open Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def dest : Tabulate 48 := ⟨3,2,35,47,8,10,by decide,by decide⟩
def relocate : Prog :=
  .seq (.op (.alu .wordAdd 2 ![33,35])) <| .seq (.op (.alu .wordAdd 2 ![2,2])) (dest.copy 46)
def transferCost (n : ℕ) := 1+(1+(1+((n+1+1+(n+1+1))*7+2)))

theorem relocate_spec (h : Header s n) (fit : endPtr n < 2^w)
    (out : slice 46 enc w (parts (samples A)) s) :
    ∃ t, Exec w relocate s t (transferCost n) ∧ Header t n ∧
      OutputsSlice t.mem (gridEnd n) (enc.encode (parts (samples A))) := by
  obtain ⟨p,ptr,_,room,cells,valid⟩ := out
  have eq : p = Sampling.first n := Sum.inl.inj (ptr.symm.trans h.ret)
  subst p
  let l := enc.encode (parts (samples A))
  let a := (s.set 2 (.inl (n+1+1))).set 2 (.inl l.length)
  have same : Header a n := h.keep (fun i hi => by simp [a,Data.set,show i ≠ 2 by omega])
  have high : Sampling.first n + l.length < 2^w := by
    unfold l; rw [parts_length]
    unfold endPtr dstIm dstRe srcIm start imagBase secondHead realBase at fit
    omega
  have le : gridEnd n ≤ Sampling.first n := Nat.le_add_left ..
  let z := fun j : Fin l.length => l.get j
  let P := fun i : Fin 48 => i = 2 ∨ 32 ≤ i
  obtain ⟨t,run,_,data,regs,_⟩ := dest.copy_spec P (src := 46) (n := l.length) (z := z)
    (s := a) (fun j hj => by change j ≠ 3 ∧ j ≠ 10 ∧ j ≠ 8; unfold P at hj; omega)
    (by decide) (by decide) (by decide) same.one rfl same.grid same.ret (by omega : l.length < 2^w)
    (by omega) room (Or.inr le) (fun j => cells j.val j.isLt)
    (fun j => valid _ (List.get_mem ..))
  have num : l.length = n+1+1+(n+1+1) := parts_length _
  have go : Exec w relocate s t (transferCost n) := by
    unfold a at run
    rw [num] at run
    exact (exec_wordAdd h.len h.one (by omega)).seq
      ((exec_wordAdd (u := n+1+1) (v := n+1+1) rfl rfl (by omega)).seq run)
  exact ⟨_,go,same.keep (fun j hj => regs j (Or.inr hj)),fun i hi => data ⟨i,hi⟩⟩

def problem (A : Table n) : MatrixAlgorithms.Elimination.Two ℚ :=
  ⟨⟨⟨n+1,gridMatrix n⟩,fun i => (samples A)[i.val].1⟩,fun i => (samples A)[i.val].2⟩

theorem solver_cells (grid : OutputsSlice s.mem 0 ((squareEnc ℚ).encode ⟨n+1,gridMatrix n⟩))
    (cells : OutputsSlice s.mem (gridEnd n) (enc.encode (parts (samples A)))) :
    OutputsSlice s.mem 0 ((MatrixAlgorithms.Elimination.twoEnc ℚ).encode (problem A)) := by
  let l := (squareEnc ℚ).encode ⟨n+1,gridMatrix n⟩
  have len : l.length = gridEnd n := by
    change (.inl (n+1) :: .inl (n+1) ::
      Rational.vector.encode (List.ofFn (flat (gridMatrix n)))).length = _
    rw [vectorCells,List.length_cons,List.length_cons,List.length_cons,List.length_ofFn]
    unfold gridEnd MatrixAlgorithms.Elimination.lastCell
    omega
  change OutputsSlice s.mem 0 ((l ++ Rational.vector.encode (parts (samples A)).1) ++
    Rational.vector.encode (parts (samples A)).2)
  rw [List.append_assoc]
  exact joinSlices grid (by rw [len,Nat.zero_add]; exact cells)

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation

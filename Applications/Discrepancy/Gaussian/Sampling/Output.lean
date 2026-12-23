import Applications.Discrepancy.Gaussian.Sampling.Header

/-! A contiguous pair of length-prefixed vectors, the same format
as the two right-hand sides in the interpolation solve. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def parts (y : Vector G m) : List ℚ × List ℚ :=
  (List.ofFn fun i : Fin m => y[i.val].1,List.ofFn fun i : Fin m => y[i.val].2)

abbrev enc := MatrixAlgorithms.Rational.pairEnc

theorem parts_length (y : Vector G m) : (enc.encode (parts y)).length = (m+1)+(m+1) := by
  simp only [enc,MatrixAlgorithms.Rational.pairEnc,parts,encProd_encode,Rational.vector,
    vectorCells,List.length_append,List.length_cons,List.length_ofFn]

def finish : Prog := .seq (.op (.store 46 33)) (storeAt 33 15 38 33)

theorem finish_spec (h : Prefix w A (n+1) s) (fit : endPtr n < 2^w) :
    ∃ t, Exec w finish s t 3 ∧ Header t n ∧ slice 46 enc w (parts (samples A)) t := by
  have room : first n+(n+1+1+(n+1+1)) < 2^w := by
    unfold endPtr dstIm dstRe srcIm start imagBase secondHead realBase at fit
    omega
  have dim : n+1 < 2^w := by omega
  have start := h.head.ret
  have len := h.head.len
  have left := Exec.store (k := w) (x := s) (addr := 46) (src := 33) (a := first n)
    (by simp [address,start,show first n < 2^w by omega]) (by simp [admissible,len,dim])
  rw [len] at left
  let a := s.write (first n) (.inl (n+1))
  have right := exec_storeWordAt (s := a) (w := w) (base := 38) (index := 33)
    (tmp := 15) (src := 33) (a := realBase n) (i := n+1) (j := n+1)
    (by exact h.head.realPtr) (by exact len) (by unfold realBase; omega)
    (by decide) (by exact len) dim
  let t := (a.set 15 (.inl (secondHead n))).write (secondHead n) (.inl (n+1))
  have keep : High s t := fun i hi => Function.update_of_ne (by omega : i ≠ 15) _ _
  have g := h.head.keep keep
  refine ⟨_,left.seq right,g,first n,g.ret,by omega,by rw [parts_length]; omega,?_,?_⟩
  · rw [enc,MatrixAlgorithms.Rational.pairEnc,encProd_encode]
    apply joinSlices
    · rw [parts]
      apply vectorSlice.mpr
      exact ⟨(Function.update_of_ne (by unfold secondHead realBase; omega :
          first n ≠ secondHead n) _ _).trans (Function.update_self ..),fun i =>
        (Function.update_of_ne (by unfold secondHead realBase; omega :
          first n+1+i.val ≠ secondHead n) _ _).trans
          ((Function.update_of_ne (by omega : first n+1+i.val ≠ first n) _ _).trans
            (h.pair i i.isLt).1)⟩
    · have l : first n+(Rational.vector.encode (parts (samples A)).1).length = secondHead n := by
        simp only [parts,Rational.vector,vectorCells,List.length_cons,List.length_ofFn,
          secondHead,realBase]; omega
      rw [l,parts]
      apply vectorSlice.mpr
      exact ⟨Function.update_self ..,fun i =>
        (Function.update_of_ne (by omega : secondHead n+1+i.val ≠ secondHead n) _ _).trans
          ((Function.update_of_ne (by unfold secondHead realBase; omega :
            secondHead n+1+i.val ≠ first n) _ _).trans (h.pair i i.isLt).2)⟩
  · intro z hz
    simp only [enc,MatrixAlgorithms.Rational.pairEnc,encProd_encode,parts,Rational.vector,
      vectorCells,List.mem_append,List.mem_cons,List.mem_ofFn] at hz
    rcases hz with (rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩) <;> first | rfl | exact decide_eq_true dim

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling

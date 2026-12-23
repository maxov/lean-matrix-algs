import Applications.Discrepancy.Projection.Basis.Start
import Algorithms.Matrix.RowMajor.Backfill

/-! Return both the basis membership vector and the actual independent
rows. The three header words record the row count, width and cell count. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

abbrev encoding := encProd Rational.vector (tableEnc ℚ)
def result (J : Matrix (Fin n) (Fin d) ℚ) : List ℚ × Table ℚ :=
  let S := (select J).1
  (List.ofFn (mask S),⟨S.card,d,packedRows J S⟩)

def slots : Backfill 48 := ⟨30,25,31,27,10,by decide⟩

def finish : Prog := .seq (.op (.store 24 26)) slots.program

theorem finish_spec (l : Layout w p b n d) (h : Selected s a w p b J) :
    ∃ t, Exec w finish a t 8 ∧ slice 24 encoding w (result J) t := by
  let S := (select J).1
  have fit := h.flags.fit
  have head := Exec.store (k := w) (x := a) (addr := 24) (src := 26) (a := b)
    (by simp [address,h.head.base,show b < 2^w by omega])
    (by simp [admissible,h.head.rows,l.rows])
  rw [h.head.rows] at head
  let x := a.write b (.inl n)
  have mat : Packed x w b J S := by
    refine ⟨h.rows.fit,fun i => ?_⟩
    exact (Function.update_of_ne (show start b n+i.val ≠ b by unfold start; omega) _ _).trans
      (h.rows.cell i)
  obtain ⟨t,run,ptr,⟨q,eq,_,room,table,valid⟩,regs,away⟩ :=
    slots.spec (s := x) (p := b+1+n) h.head.one h.cur.size h.head.cols h.head.dest
      ((card_le S).trans_lt l.rows) l.cols mat
  obtain rfl := Sum.inl.inj (eq.symm.trans ptr)
  have ret := (regs 24 (by decide) (by decide)).trans h.head.base
  have len : t.mem b = .inl n := (away _ (by omega)).trans (Function.update_self ..)
  have flags : ∀ i : Fin n, t.mem (b+1+i.val) = .inr (mask S i) := fun i =>
    (away _ (by omega)).trans ((Function.update_of_ne (by omega : b+1+i.val ≠ b) _ _).trans
      (h.flags.cell i))
  obtain ⟨r,ret',_,_,bits,ok⟩ := vectorResult (w := w) ret (by omega) len flags
  have er : r = b := Sum.inl.inj (ret'.symm.trans ret)
  subst r
  have length : (Rational.vector.encode (List.ofFn (mask S))).length = n+1 := by
    rw [vectorCells,List.length_cons,List.length_ofFn]
  refine ⟨_,head.seq run,b,ret,by omega,?_,?_,?_⟩
  all_goals simp only [encoding,result,encProd_encode]
  · rw [List.length_append,length,← Nat.add_assoc,show b+(n+1) = b+1+n by omega]
    exact room
  · apply joinSlices bits
    rw [length,show b+(n+1) = b+1+n by omega]
    exact table
  · intro z hz
    exact (List.mem_append.mp hz).elim (ok z) (valid z)

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

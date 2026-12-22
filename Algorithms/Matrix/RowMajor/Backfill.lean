import Algorithms.Matrix.RowMajor.Layout
import Algorithms.Machine.Algebraic.Region

/-! Prepend the header of a table after its size has become known.
The caller supplies three spare words immediately before the entries.
The start of the completed table is left in the pointer register. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {K : Type} [Field K] [LinearOrder K] {r w p m n : ℕ} {s : Data (ordered K) r}

structure Backfill (r : ℕ) where
  ptr : Fin r
  one : Fin r
  rows : Fin r
  cols : Fin r
  len : Fin r
  safe : ptr ≠ one ∧ ptr ≠ rows ∧ ptr ≠ cols ∧ ptr ≠ len ∧
    len ≠ one ∧ len ≠ rows ∧ len ≠ cols

namespace Backfill

variable (u : Backfill r)

def prepend (src : Fin r) : Code (ordered K) r :=
  .seq (.op (.alu .wordSub u.ptr ![u.ptr,u.one])) (.op (.store u.ptr src))

theorem prepend_spec {src : Fin r} (safe : u.ptr ≠ src) (ptr : s.regs u.ptr = .inl (p+1))
    (one : s.regs u.one = .inl 1) (val : s.regs src = .inl m) (fit : p+1 < 2^w) (size : m < 2^w) :
    Exec w (u.prepend src) s ((s.set u.ptr (.inl p)).write p (.inl m)) 2 := by
  have move := exec_wordSub (dst := u.ptr) ptr one fit (by omega)
  rw [Nat.add_sub_cancel] at move
  have put := Exec.store (k := w) (x := s.set u.ptr (.inl p)) (addr := u.ptr) (src := src) (a := p)
    (by simp [address,Data.set,show p < 2^w by omega])
    (by simp [admissible,Data.set,safe.symm,val,size])
  rw [show (s.set u.ptr (.inl p)).regs src = .inl m by simp [Data.set,safe.symm,val]] at put
  exact move.seq put

def program : Code (ordered K) r :=
  .seq (.op (.alu .wordMul u.len ![u.rows,u.cols])) <| .seq (u.prepend u.len) <|
    .seq (u.prepend u.cols) (u.prepend u.rows)

theorem spec {A : Matrix (Fin m) (Fin n) K} (one : s.regs u.one = .inl 1)
    (rows : s.regs u.rows = .inl m) (cols : s.regs u.cols = .inl n)
    (ptr : s.regs u.ptr = .inl (p+3)) (hm : m < 2^w) (hn : n < 2^w)
    (mat : ArrayAt s w (p+3) (flat A)) :
    ∃ t, Exec w u.program s t 7 ∧ t.regs u.ptr = .inl p ∧
      slice u.ptr (tableEnc K) w ⟨m,n,A⟩ t ∧
      (∀ i, i ≠ u.ptr → i ≠ u.len → t.regs i = s.regs i) ∧ UnchangedOutside s t p 3 := by
  obtain ⟨po,pr,pc,pl,lo,lr,lc⟩ := u.safe
  have room := mat.fit
  have size : m*n < 2^w := by omega
  have mul := exec_wordMul (dst := u.len) rows cols hm hn size
  let b := s.set u.len (.inl (m*n))
  have len := u.prepend_spec (s := b) (p := p+2) pl
    (by simp [b,Data.set,pl,ptr]) (by simp [b,Data.set,lo.symm,one])
    (by simp [b,Data.set]) (by omega) size
  let c := (b.set u.ptr (.inl (p+2))).write (p+2) (.inl (m*n))
  have width := u.prepend_spec (s := c) (p := p+1) pc
    (by simp [c,Data.set,Data.write]) (by simp [c,b,Data.set,Data.write,po.symm,lo.symm,one])
    (by simp [c,b,Data.set,Data.write,pc.symm,lc.symm,cols]) (by omega) hn
  let d := (c.set u.ptr (.inl (p+1))).write (p+1) (.inl n)
  have height := u.prepend_spec (s := d) (p := p) pr (by simp [d,Data.set,Data.write])
    (by simp [d,c,b,Data.set,Data.write,po.symm,lo.symm,one])
    (by simp [d,c,b,Data.set,Data.write,pr.symm,lr.symm,rows]) (by omega) hm
  let t := (d.set u.ptr (.inl p)).write p (.inl m)
  have ret : t.regs u.ptr = .inl p := by simp [t,Data.write,Data.set]
  have away : UnchangedOutside s t p 3 := by
    intro i hi
    simp [t,d,c,b,Data.write,Data.set,show i ≠ p by omega,show i ≠ p+1 by omega,
      show i ≠ p+2 by omega]
  refine ⟨t,mul.seq (len.seq (width.seq height)),ret,⟨p,ret,by omega,?_,?_,?_⟩,
    fun i hi hj => by simp [t,d,c,b,Data.set,Data.write,hi,hj],away⟩
  all_goals simp only [tableEnc,ValueEncoding.comap,encProd_encode,encWord_encode,
    List.singleton_append,vectorCells]
  · simp only [List.length_cons,List.length_ofFn]
    omega
  · rw [outputsSlice_cons,outputsSlice_cons,outputsSlice_cons]
    refine ⟨by simp [t,Data.write],by simp [t,d,Data.write,Data.set],
      by simp [t,d,c,Data.write,Data.set,show p+1+1 ≠ p by omega],?_⟩
    intro i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn]
    exact (away _ (by omega)).trans (mat.cell ⟨i,hi⟩)
  · intro v hv
    simp only [List.mem_cons,List.mem_ofFn] at hv
    rcases hv with rfl|rfl|rfl|⟨i,rfl⟩
    · exact decide_eq_true hm
    · exact decide_eq_true hn
    · exact decide_eq_true size
    · rfl

end Backfill
end
end MatrixAlgorithms.Dense

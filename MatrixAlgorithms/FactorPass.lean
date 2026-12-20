import MatrixAlgorithms.SparseFactor
import MatrixAlgorithms.SparseProduct

/-! The factor stores one triple per edit. Each edit reads the current
source value, even when a previous edit has changed it. The transpose
reads the same triples backwards with the two index pointers exchanged. -/
namespace MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {n z r c v p w : ℕ} {s : D} {x : Vec n}

def entries (l : List (Edit n)) : COO n n l.length :=
  ⟨fun i => (l.get i).dst, fun i => (l.get i).src, fun i => (l.get i).weight⟩

private def position (back : Bool) (i : Fin z) : Fin z :=
  if back then ⟨z-1-i.val, by omega⟩ else i

def term (back : Bool) : Block :=
  if back then
    .seq (.op (.alu .wordSub 11 ![2,1])) <| .seq (.op (.alu .wordSub 11 ![11,3]))
      (COO.contribution 11)
  else COO.contribution 3

private theorem term_spec (back : Bool) {a : COO n n z}
    (ptr : COO.Pointers s z r c v p p) (mat : COO.Arrays s r c v a)
    (data : Holds s p x) (i : Fin z) (idx : s.regs 3 = .inl i.val)
    (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p) (room : p+n < 2^w) :
    ∃ e, ExecWithin w (term back) s e (if back then 11 else 9) ∧
      e.regs 9 = .inl (a.row (position back i)).val ∧
      e.regs 8 = .inr (a.value (position back i) * x (a.col (position back i))) ∧
      e.regs 3 = .inl i.val ∧ Keep s e ∧ e.mem = s.mem := by
  cases back
  · obtain ⟨e,run,row,val,same,k,mem⟩ := COO.contribution_spec ptr mat data i idx (by decide)
      (by omega : r+z ≤ 2^w) (by omega) (by omega) room.le (by omega)
    exact ⟨_,run,row,val,same.trans idx,k,mem⟩
  · have pos := i.isLt
    have sub := exec_wordSub (dst := 11) ptr.len ptr.one (by omega : z < 2^w) (by omega)
    have rev := exec_wordSub (s := s.set 11 (.inl (z-1))) (a := 11) (b := 3)
      (dst := 11) (j := i.val) rfl idx (by omega : z-1 < 2^w) (by omega)
    let d := (s.set 11 (.inl (z-1))).set 11 (.inl (z-1-i.val))
    have keep : Keep s d := by
      intro j hj
      obtain ⟨_,_,_,_,h11⟩ := protected_ne hj
      simp [d,Data.set,h11]
    have mat' : COO.Arrays d r c v a := ⟨mat.row,mat.col,mat.weight⟩
    obtain ⟨e,run,row,val,same,k,mem⟩ := COO.contribution_spec (ptr.keep keep)
      mat' (x := x) data (position true i) (ix := 11) rfl (by decide)
      (by omega : r+z ≤ 2^w) (by omega) (by omega) room.le (by omega)
    exact ⟨_,sub.within.seq (rev.within.seq run),row,val,same.trans idx,keep.trans k,mem⟩

private theorem sweep_spec (back : Bool) (l : List (Edit n)) {a : COO n n l.length}
    (atIndex : ∀ i, let j := position back i
      a.row j = (l.get i).dst ∧ a.col j = (l.get i).src ∧ a.value j = (l.get i).weight)
    (ptr : COO.Pointers s l.length r c v p p) (mat : COO.Arrays s r c v a)
    (data : Holds s p x) (hr : r+l.length ≤ p) (hc : c+l.length ≤ p)
    (hv : v+l.length ≤ p) (room : p+n < 2^w) :
    ∃ t, ExecWithin w (scatter (term back)) s t (1+(l.length*((if back then 11 else 9)+7)+2)) ∧
      Writes w (scatter (term back)) s p n ∧ Holds t p (run l x) ∧ Keep s t ∧ Outside s t p n := by
  let state (i : ℕ) := run (l.take i) x
  let dst (i : Fin l.length) := (l.get i).dst
  let val (i : Fin l.length) := (l.get i).weight * state i.val (l.get i).src
  have next (i : Fin l.length) (j : Fin n) :
      state (i.val+1) j = state i.val j + (if j = dst i then val i else 0) := by
    simp only [state, List.take_succ_eq_append_getElem i.isLt, run, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Edit.apply, Pi.add_apply, Pi.single_apply, dst, val, List.get_eq_getElem]
  have read : readOnly (term back) := by cases back <;> rfl
  have last : run l x = state l.length := by simp [state]
  rw [last]
  apply scatterFold_spec dst val x state rfl next ptr.toBounds ptr.dest (by omega) room.le data read
  intro i d keep rest current idx
  obtain ⟨e,exec,row,value,same,k,mem⟩ := term_spec back (ptr.keep keep)
    (mat.keep rest hr hc hv) current i idx hr hc hv room
  obtain ⟨h₁,h₂,h₃⟩ := atIndex i
  rw [h₁] at row
  rw [h₂,h₃] at value
  exact ⟨e,exec,row,value,same,k,mem⟩

theorem forward (l : List (Edit n)) (ptr : COO.Pointers s l.length r c v p p)
    (mat : COO.Arrays s r c v (entries l)) (data : Holds s p x)
    (hr : r+l.length ≤ p) (hc : c+l.length ≤ p) (hv : v+l.length ≤ p) (room : p+n < 2^w) :
    ∃ t, ExecWithin w (scatter (term false)) s t (1+(l.length*16+2)) ∧
      Writes w (scatter (term false)) s p n ∧ Holds t p (run l x) ∧ Keep s t ∧ Outside s t p n :=
  sweep_spec false l (fun _ => ⟨rfl,rfl,rfl⟩) ptr mat data hr hc hv room

theorem backward (l : List (Edit n)) (ptr : COO.Pointers s l.length c r v p p)
    (mat : COO.Arrays s r c v (entries l)) (data : Holds s p x)
    (hr : r+l.length ≤ p) (hc : c+l.length ≤ p) (hv : v+l.length ≤ p) (room : p+n < 2^w) :
    ∃ t, ExecWithin w (scatter (term true)) s t (1+(l.length*18+2)) ∧
      Writes w (scatter (term true)) s p n ∧ Holds t p (run (transposed l) x) ∧
      Keep s t ∧ Outside s t p n := by
  have len : (transposed l).length = l.length := by simp [transposed]
  rw [← len]
  -- Index the original arrays by the size of the physical storage.
  let a : COO n n (transposed l).length :=
    ⟨fun i => (l.get (Fin.cast len i)).src,fun i => (l.get (Fin.cast len i)).dst,
     fun i => (l.get (Fin.cast len i)).weight⟩
  have mat' : COO.Arrays s c r v a := ⟨fun i => mat.col (Fin.cast len i),
    fun i => mat.row (Fin.cast len i),fun i => mat.weight (Fin.cast len i)⟩
  apply sweep_spec true (transposed l) _ (len.symm ▸ ptr) mat' data (by omega) (by omega)
    (by omega) room
  intro i
  have eq : (transposed l).get i = (l.get (Fin.cast len (position true i))).swap := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [position, transposed]
  rw [eq]
  exact ⟨rfl,rfl,rfl⟩

end
end MatrixAlgorithms.SparseFactor

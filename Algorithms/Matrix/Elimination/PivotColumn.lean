import Algorithms.Matrix.Elimination.Theory.GaussJordan
import Algorithms.Matrix.RowMajor.ProductKernel
import Algorithms.Matrix.RowMajor.Transpose
import Algorithms.Matrix.Core.Copy

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

/-- A lives at q. The three buffers at p contain X, the current column
of XA and the updated X. None of them need initialization by the caller. -/
abbrev colBase (p n : ℕ) := p+n*n
abbrev temp (p n : ℕ) := colBase p n+n
abbrev scratch (n : ℕ) := n*n+n+n*n

structure Space (w n q p : ℕ) : Prop where
  sep : q+n*n ≤ p
  room : p+scratch n < 2^w

theorem Space.fits (h : Space w n q p) : n < 2^w ∧ n*n < 2^w ∧
    colBase p n+n < 2^w ∧ temp p n+n*n < 2^w := by
  have room := h.room
  unfold scratch at room
  unfold temp colBase
  omega

structure Args (n q p : ℕ) (s : D) : Prop extends Bounds s (n*n) where
  mat : s.regs 5 = .inl q
  inv : s.regs 6 = .inl p
  dim : s.regs 14 = .inl n
  col : s.regs 18 = .inl (colBase p n)
  next : s.regs 19 = .inl (temp p n)

theorem Args.keep (h : Args n q p s) (save : ∀ i : Reg, Protected i → i ≠ 4 → i ≠ 13 →
    i ≠ 17 → i ≠ 7 → i ≠ 21 → d.regs i = s.regs i) : Args n q p d := by
  obtain ⟨⟨one,len⟩,mat,inv,dim,col,next⟩ := h
  constructor
  · constructor <;> rw [save] <;> first | assumption | decide
  all_goals rw [save] <;> first | assumption | decide

def product : Block :=
  .seq (.op (.alu .wordDiv 9 ![3,14])) <| .seq (.op (.alu .wordMod 10 ![3,14])) <|
  .seq (.op (.alu .wordMul 10 ![14,10])) <| .seq (.op (.alu .wordAdd 10 ![17,10])) <|
  .seq (loadAt 8 8 5 10) <| .seq (loadAt 11 11 6 3) (.op (.alu .mul 8 ![11,8]))

theorem column_spec (sp : Space w n q p) (h : Args n q p s) (idx : s.regs 17 = .inl k.val)
    (dest : s.regs 4 = .inl (colBase p n)) (cur : s.regs 13 = .inl (colBase p n))
    (input : Holds s q (flat A)) (data : Holds s p (flat X)) :
    ∃ t, Exec w (zeroScatter product) s t (4*n + n*n*16 + 7) ∧
      Holds t (colBase p n) (column A X k) ∧
      Frame (M := real) {3,8,9,10,11,13} (Set.Ico (colBase p n) (colBase p n+n)) s t := by
  obtain ⟨fit,count,room,_⟩ := sp.fits
  have sep := sp.sep
  have base : colBase p n = p+n*n := rfl
  have eq := Dense.grouped (fun (i j : Fin n) => X i j * A j k)
  have col : column A X k = fun i => ∑ j, X i j * A j k := rfl
  suffices ∀ d : D, (∀ i ∉ ({8,13,11} : Set Reg), d.regs i = s.regs i) →
      Outside s d (colBase p n) n → Holds d (colBase p n) (0 : Vec n) →
      ∃ t, Exec w (scatter product) d t (1+(n*n*16+2)) ∧
        Writes w (scatter product) d (colBase p n) n ∧
        Holds t (colBase p n) (column A X k) ∧ Keep d t ∧ Outside d t (colBase p n) n by
    obtain ⟨t,run,_,out,_,frame⟩ := zeroScatter_spec cur h.dim h.one room this
    exact ⟨_,run,out,frame⟩
  intro d regs before zeros
  have head : Bounds d (n*n) :=
    ⟨(regs 1 (by decide)).trans h.one,(regs 2 (by decide)).trans h.len⟩
  rw [col,← eq]
  apply scatter_spec (b := 9) _ _ _ head ((regs 4 (by decide)).trans dest)
    count room.le zeros rfl
  intro l u keep rest i
  let j := l.modNat
  have dim := (keep 14 (by decide)).trans ((regs 14 (by decide)).trans h.dim)
  have pivot := (keep 17 (by decide)).trans ((regs 17 (by decide)).trans idx)
  have mat := (keep 5 (by decide)).trans ((regs 5 (by decide)).trans h.mat)
  have inv := (keep 6 (by decide)).trans ((regs 6 (by decide)).trans h.inv)
  have pos := Nat.zero_lt_of_lt k.isLt
  have a := offset_lt j k
  have read (z) (lt : z < colBase p n) : u.mem z = s.mem z :=
    (rest _ (.inl lt)).trans (before _ (.inl lt))
  have left := (read _ (by omega : q+(k.val+n*j.val) < colBase p n)).trans (cell input j k)
  have right := (read _ (by omega : p+l.val < colBase p n)).trans (data l)
  unfold product
  refine ⟨_,thenDo 8 (exec_wordDiv i dim (l.isLt.trans count) fit pos) <|
    thenDo 7 (exec_wordMod (i := l.val) (j := n) (by exact i) (by exact dim)
      (l.isLt.trans count) fit pos) <|
    thenDo 6 (exec_wordMul (i := n) (j := j.val) (by exact dim) rfl fit (j.isLt.trans fit)
      (by omega)) <|
    thenDo 5 (exec_wordAdd (u := k.val) (v := n*j.val) (by exact pivot) rfl (by omega)) <|
    thenDo 3 (exec_loadFieldAt (a := q) (i := k.val+n*j.val) (by exact mat) rfl (by omega) left) <|
    thenDo 1 (exec_loadFieldAt (a := p) (i := l.val) (by exact inv) (by exact i) (by omega) right)
      (exec_mul (x := flat X l) (y := A j k) rfl rfl),rfl,rfl,i,?_,rfl⟩
  intro r hr
  obtain ⟨_,b,c,g,f⟩ := protected_ne hr
  simp [Data.set,b,c,g,f]

end
end MatrixAlgorithms.Elimination

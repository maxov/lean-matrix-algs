import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Matrix.RowMajor.Theory

/-! A separate histogram per row of a packed label table. Both the
input and scratch array use the same row-major offsets. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.RowHistogram
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Kernel RAMLib RAMLib.Algebraic
variable {k n p q w : ℕ} {s : D} (labels : Fin (k*n) → Fin n)

def key (i : Fin (k*n)) : Fin (k*n) := finProdFinEquiv (i.divNat, labels i)

def counts := scattered (key labels) (fun _ => 1) 0

def locate : Block :=
  .seq (loadAt 9 10 5 3) <| .seq (.op (.alu .wordDiv 10 ![3,15])) <|
  .seq (.op (.alu .wordMul 10 ![15,10])) (.op (.alu .wordAdd 9 ![9,10]))

theorem locate_spec (i : Fin (k*n)) (cur : s.regs 3 = .inl i.val)
    (src : s.regs 5 = .inl p) (cols : s.regs 15 = .inl n)
    (wide : n < 2^w) (fit : p+k*n < 2^w) (cell : s.mem (p+i.val) = .inl (labels i).val) :
    ∃ d, Exec w locate s d 5 ∧ d.regs 9 = .inl (key labels i).val ∧
      d.regs 3 = .inl i.val ∧ Keep s d ∧ d.mem = s.mem := by
  have x := (labels i).isLt
  have bound := Dense.offset_lt i.divNat (labels i)
  have pos : 0 < n := by omega
  have a : i.divNat.val ≤ i.val := Nat.div_le_self ..
  have b := i.isLt
  have go : Exec w locate s _ 5 :=
    thenDo 3 (exec_loadWordAt src cur (by omega) (x.trans wide) cell) <|
    thenDo 2 (exec_wordDiv (i := i.val) (j := n) (by exact cur) (by exact cols)
      (by omega) wide pos) <|
    thenDo 1 (exec_wordMul (i := n) (j := i.divNat.val) (by exact cols) rfl
      wide (by omega) (by omega)) (exec_wordAdd (u := (labels i).val)
        (v := n*i.divNat.val) rfl rfl (by omega))
  refine ⟨_,go,rfl,cur,?_,rfl⟩
  intro j hj
  obtain ⟨_,_,a,b,_⟩ := protected_ne hj
  simp [Data.set,a,b]

def tick : Block := .seq locate (.op (.const 8 (.rational 1)))

theorem histogram (h : Bounds s (k*n)) (src : s.regs 5 = .inl p)
    (dst : s.regs 4 = .inl q) (cur : s.regs 13 = .inl q) (len : s.regs 14 = .inl (k*n))
    (cols : s.regs 15 = .inl n) (data : Indices s p labels)
    (wide : n < 2^w) (safe : p+k*n ≤ q) (room : q+k*n < 2^w) :
    ∃ t, Exec w (zeroScatter tick) s t (4*(k*n)+(k*n)*13+7) ∧
      Writes w (zeroScatter tick) s q (k*n) ∧ Holds t q (counts labels) ∧
      t.regs 13 = .inl (q+k*n) ∧ Frame (M := real) {3,8,9,10,11,13} (Set.Ico q (q+k*n)) s t := by
  apply zeroScatter_spec cur len h.one room
  intro d regs rest zero
  apply scatter_spec (key labels) (fun _ => 1) 0 (b := 6)
    ⟨(regs 1 (by decide)).trans h.one,(regs 2 (by decide)).trans h.len⟩
    ((regs 4 (by decide)).trans dst) (by omega) room.le zero rfl
  intro i u keep old idx
  obtain ⟨v,run,out,j,r,eq⟩ := locate_spec labels i idx
    ((keep 5 (by decide)).trans ((regs 5 (by decide)).trans src))
    ((keep 15 (by decide)).trans ((regs 15 (by decide)).trans cols)) wide (by omega)
    ((old _ (by omega)).trans ((rest _ (by omega)).trans (data i)))
  refine ⟨_,run.seq exec_one,out,rfl,j,?_,eq⟩
  intro l hl
  exact (Function.update_of_ne (protected_ne hl).2.1 _ _).trans (r l hl)

end MatrixAlgorithms.Indexed.RowHistogram

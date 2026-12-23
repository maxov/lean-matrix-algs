import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Matrix.RowMajor.Theory
import Algorithms.Machine.Algebraic.Equality
import Algorithms.Machine.Memory.Scratch

/-! Count occurrences of a given word in every column of a row-major
label table. A single pass handles repeated occurrences and empty rows. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.ColumnCounts
open Kernel RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {k n q p r w : ℕ} {s : D} (x : Fin (k*n) → Fin q) (key : Fin q)

def hit (i : Fin (k*n)) : ℝ := if x i = key then 1 else 0

def counts := scattered (fun i : Fin (k*n) => i.modNat) (hit x key) 0

theorem counts_eq (j : Fin n) :
    counts x key j = ∑ l : Fin k, hit x key (finProdFinEquiv (l,j)) := by
  unfold counts scattered
  rw [Pi.zero_apply,zero_add,← (finProdFinEquiv (m := k) (n := n)).sum_comp,Fintype.sum_prod_type]
  have col (l : Fin k) (v : Fin n) : (finProdFinEquiv (l,v)).modNat = v :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l,v))
  simp [col]

def test : Block :=
  .seq (loadAt 11 10 5 3) <| .seq (.op (.alu .wordMod 9 ![3,14])) <| .seq (.op (.const 8 (.rational 0)))
    (.branch (.test .wordEq ![11,15]) (.op (.const 8 (.rational 1))) .skip)

theorem test_spec (i : Fin (k*n)) (idx : s.regs 3 = .inl i.val)
    (src : s.regs 5 = .inl p) (cols : s.regs 14 = .inl n) (target : s.regs 15 = .inl key.val)
    (fit : p+k*n < 2^w) (wide : n < 2^w) (bound : q ≤ 2^w)
    (cell : s.mem (p+i.val) = .inl (x i).val) :
    ∃ t, Exec w test s t 6 ∧ t.regs 9 = .inl i.modNat.val ∧ t.regs 8 = .inr (hit x key i) := by
  have pos : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  have read := exec_loadWordAt (dst := 11) (tmp := 10) src idx
    (by omega : p+i.val < 2^w) ((x i).isLt.trans_le bound) cell
  let d := (s.set 10 (.inl (p+i.val))).set 11 (.inl (x i).val)
  have col := exec_wordMod (s := d) (dst := 9) (a := 3) (b := 14)
    idx cols (by omega : i.val < 2^w) wide pos
  let e := (d.set 9 (.inl i.modNat.val)).set 8 (.inr 0)
  have eq := wordEq_eval (s := e) (a := 11) (b := 15)
    ((x i).isLt.trans_le bound) (key.isLt.trans_le bound) rfl target
  by_cases h : (x i).val = key.val
  · exact ⟨_,read.seq (col.seq (exec_zero.seq (.branch_pos (n := 1) (eq.trans (by simp [h])) exec_one))),
      rfl,by simp [hit,Fin.ext h,Data.set]⟩
  · exact ⟨_,read.seq (col.seq (exec_zero.seq (.branch_neg (n := 0) (eq.trans (by simp [h])) .skip))),
      rfl,by simp [hit,Fin.ext_iff,h,Data.set]⟩

theorem spec (head : Bounds s (k*n)) (src : s.regs 5 = .inl p)
    (dst : s.regs 4 = .inl r) (cur : s.regs 13 = .inl r)
    (cols : s.regs 14 = .inl n) (target : s.regs 15 = .inl key.val)
    (fit : p+k*n < 2^w) (room : r+n < 2^w) (bound : q ≤ 2^w)
    (safe : p+k*n ≤ r ∨ r+n ≤ p) (data : Indices s p x) :
    ∃ t, Exec w (zeroScatter test) s t (4*n+k*n*13+7) ∧
      Writes w (zeroScatter test) s r n ∧ Holds t r (counts x key) ∧ t.regs 13 = .inl (r+n) ∧
      Frame (M := real) {3,8,9,10,11,13} (Set.Ico r (r+n)) s t := by
  apply zeroScatter_spec cur cols head.one room
  intro d regs rest zero
  apply scatter_spec (fun i : Fin (k*n) => i.modNat) (hit x key) 0 (b := 6)
    ⟨(regs 1 (by decide)).trans head.one,(regs 2 (by decide)).trans head.len⟩
    ((regs 4 (by decide)).trans dst) (by omega) room.le zero rfl
  intro i e keep old idx
  obtain ⟨f,run,output,val⟩ := test_spec x key i idx
    ((keep 5 (by decide)).trans ((regs 5 (by decide)).trans src))
    ((keep 14 (by decide)).trans ((regs 14 (by decide)).trans cols))
    ((keep 15 (by decide)).trans ((regs 15 (by decide)).trans target))
    fit (by omega) bound ((old _ (by omega)).trans ((rest _ (by omega)).trans (data i)))
  have fr := Frame.scratch run.within {8,9,10,11} (by decide)
  refine ⟨_,run,output,val,(fr.reg 3 (by decide)).trans idx,?_,fr.mem_eq⟩
  intro j hj
  obtain ⟨_,a,b,c,d⟩ := protected_ne hj
  exact fr.reg j (by simp [a,b,c,d])

end MatrixAlgorithms.Indexed.ColumnCounts

import Algorithms.Machine.Algebraic.Transfer
import Algorithms.Matrix.Core.Memory

/-! Copy the entries of a length-prefixed vector returned by pointer.
Leave the length and destination available for the next vector loop. -/
noncomputable section
namespace MatrixAlgorithms.Readback
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n v p j : ℕ} {s : Data real 15} {y : Vec n}

def transfer : Tabulate 15 := ⟨4,11,12,13,5,6,by decide,by decide⟩

def setup (len : Code real 15) (p : ℕ) : Code real 15 :=
  .seq len <|
  .seq (.op (.const 12 (.word 1))) <| .seq (.op (.const 13 (.word p)))
    (.op (.alu .wordAdd 3 ![3,12]))

def args (n p : ℕ) := setup (.op (.const 11 (.word n))) p
def copy (n p : ℕ) : Code real 15 := .seq (args n p) (transfer.copy 3)
def dynamic (p : ℕ) : Code real 15 := .seq (setup (.op (.load 11 3)) p) (transfer.copy 3)

private theorem transfer_spec {len : Code real 15} (load : Exec v len s (s.set 11 (.inl n)) 1)
    (ptr : s.regs 3 = .inl j)
    (data : ∀ i, s.mem (j+1+i.val) = .inr (y i))
    (below : p+n ≤ j) (endAt : j+(n+2) ≤ 2^v) :
    ∃ t, Exec v (.seq (setup len p) (transfer.copy 3)) s t (7*n+7) ∧
      (∀ i, t.mem (p+i.val) = .inr (y i)) ∧
      t.regs 11 = .inl n ∧ t.regs 13 = .inl p ∧
      (∀ i, i < p ∨ p+n ≤ i → t.mem i = s.mem i) := by
  have init : ∃ d, Exec v (setup len p) s d 4 ∧
      d.regs 11 = .inl n ∧ d.regs 12 = .inl 1 ∧ d.regs 13 = .inl p ∧
      d.regs 3 = .inl (j+1) ∧ d.mem = s.mem :=
    ⟨_,thenDo 3 load <|
      thenDo 2 (exec_word (by omega : 1 < 2^v)) <| thenDo 1 (exec_word (by omega : p < 2^v))
        (exec_wordAdd (u := j) (v := 1) (by exact ptr) rfl (by omega)),rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨d,setup,len,one,base,src,mem⟩ := init
  obtain ⟨e,copy,_,out,regs,rest⟩ := transfer.copy_spec (s := d) (src := 3)
    (z := fun i => Sum.inr (α := ℕ) (y i)) (fun i => i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 5)
    (by decide) (by decide) (by decide) (by decide) one len base src (by omega : n < 2^v)
    (by omega) (by omega) (.inr (by omega)) (fun i => (congrFun mem _).trans (data i)) (fun _ => rfl)
  rw [show 7*n+7 = 4+(1+(n*7+2)) by omega]
  exact ⟨_,setup.seq copy,out,(regs 11 (by decide)).trans len,(regs 13 (by decide)).trans base,
    fun i hi => (rest i hi).trans (congrFun mem i)⟩


theorem copy_spec (ptr : s.regs 3 = .inl j)
    (data : ∀ i, s.mem (j+1+i.val) = .inr (y i))
    (below : p+n ≤ j) (endAt : j+(n+2) ≤ 2^v) :
    ∃ t, Exec v (copy n p) s t (7*n+7) ∧
      (∀ i, t.mem (p+i.val) = .inr (y i)) ∧
      t.regs 11 = .inl n ∧ t.regs 13 = .inl p ∧
      (∀ i, i < p ∨ p+n ≤ i → t.mem i = s.mem i) := by
  exact transfer_spec (exec_word (by omega : n < 2^v)) ptr data below endAt

theorem dynamic_spec (ptr : s.regs 3 = .inl j)
    (size : s.mem j = .inl n) (data : ∀ i, s.mem (j+1+i.val) = .inr (y i))
    (below : p+n ≤ j) (endAt : j+(n+2) ≤ 2^v) :
    ∃ t, Exec v (dynamic p) s t (7*n+7) ∧
      (∀ i, t.mem (p+i.val) = .inr (y i)) ∧
      t.regs 11 = .inl n ∧ t.regs 13 = .inl p ∧
      (∀ i, i < p ∨ p+n ≤ i → t.mem i = s.mem i) := by
  exact transfer_spec (exec_read ptr size (by omega) (decide_eq_true (by omega : n < 2^v)))
    ptr data below endAt

end MatrixAlgorithms.Readback

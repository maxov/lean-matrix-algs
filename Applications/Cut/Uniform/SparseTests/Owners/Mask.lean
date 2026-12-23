import Applications.Cut.Uniform.SparseTests.Owners.Resident
import Algorithms.Matrix.Indexed.ColumnCounts
import Algorithms.Graph.Cut.Theory

/-! Recover a cut from a test index by counting its label in each
vertex column. Every test belongs to exactly one level, so the
counts are precisely its zero-one indicator. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open Sides MatrixAlgorithms Kernel Indexed.ColumnCounts GraphAlgorithms
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m k q w p : ℕ} {s : D} {f : Fin k → Fin n → Option (Fin q)}
    {is : List (Fin q)} {ls : List (Fin k)} {test : Fin q → Side ℝ (List.finRange n)}

theorem indicator_eq (lay : Layout (List.finRange n) is test ls f) (i : Fin q) :
    counts (flat f) i.castSucc = Cut.indicator (test i).val.toFinset := by
  obtain ⟨level,part⟩ := lay.parts
  funext j
  rw [counts_eq]
  have eq (l : Fin k) :
      flat f (finProdFinEquiv (l,j)) = i.castSucc ↔ level i = l ∧ j ∈ (test i).val := by
    rw [get_flat,← part]
    exact inject.eq_iff (a := f l j) (b := some i)
  simp [hit,eq,ite_and,Cut.indicator]

def maskArgs (n m k p : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word (k*n)))) <|
  .seq (.op (.const 4 (.word p))) <| .seq (.op (.copy 13 4)) <|
  .seq (.op (.const 5 (.word (table m)))) <| .seq (.op (.const 14 (.word n)))
    (.op (.copy 15 8))

def mask (n m k p : ℕ) : Block :=
  .seq (maskArgs n m k p) <| .seq (zeroScatter Indexed.ColumnCounts.test) (.op (.copy 8 15))

theorem mask_spec (lay : Layout (List.finRange n) is test ls f) (i : Fin q)
    (key : s.regs 8 = .inl i.val) (labels : Indices s (table m) (flat f))
    (fit : q < 2^w) (safe : start n m k ≤ p) (room : p+n < 2^w) :
    ∃ t, Exec w (mask n m k p) s t (4*n+k*n*13+15) ∧
      Holds t p (Cut.indicator (test i).val.toFinset) ∧ t.regs 8 = s.regs 8 ∧
      t.regs 17 = s.regs 17 ∧ t.regs 18 = s.regs 18 ∧ Outside s t p n := by
  unfold start at safe
  have pos : 0 < q := Nat.zero_lt_of_lt i.isLt
  have args : ∃ d, Exec w (maskArgs n m k p) s d 7 ∧ Bounds d (k*n) ∧
      d.regs 5 = .inl (table m) ∧ d.regs 4 = .inl p ∧ d.regs 13 = .inl p ∧
      d.regs 14 = .inl n ∧ d.regs 15 = .inl i.val ∧ d.mem = s.mem := by
    refine ⟨_,thenDo 6 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 5 (exec_word (by omega : k*n < 2^w)) <| thenDo 4 (exec_word (by omega : p < 2^w)) <|
      thenDo 3 (exec_copy (n := p) rfl (by omega)) <|
      thenDo 2 (exec_word (by omega : table m < 2^w)) <| thenDo 1 (exec_word (by omega : n < 2^w))
      (exec_copy (n := i.val) (by exact key) (by omega)),⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨d,init,h,src,dst,cur,len,target,mem⟩ := args
  obtain ⟨e,go,_,out,_,fr⟩ := Indexed.ColumnCounts.spec (flat f) i.castSucc h src dst cur
    len target (by omega : table m+k*n < 2^w) room (by omega) (.inl safe)
    (fun j => (congrFun mem _).trans (labels j))
  have restore := exec_copy (dst := 8) ((fr.reg 15 (by decide)).trans target)
    (by omega : i.val < 2^w)
  have run := init.seq (go.seq restore)
  rw [indicator_eq lay i] at out
  rw [show 4*n+k*n*13+15 = 7+(4*n+k*n*13+7+1) by omega]
  exact ⟨_,run,out,key.symm,Frame.saved run.within 17 (by rfl),Frame.saved run.within 18 (by rfl),
    fun j hj => (fr.mem j (by simp; omega)).trans (congrFun mem j)⟩

end UniformCut.SparseTests.Owners

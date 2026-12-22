import Algorithms.Machine.Memory.Scratch
import Algorithms.Graph.Congestion.Refinement
import Algorithms.Matrix.Core.Copy

/-! Preserve the unrefined rows in the hierarchy and run the suffix
algorithm on a separate copy. Only the current prefix is copied. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V]
    {w r p : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {ps : List (V → V)} {k n : ℕ}

def startCopy (r : ℕ) : Block :=
  .seq (.op (.alu .wordAdd 20 ![4,3])) <| .seq (.op (.alu .wordMul 2 ![5,3])) <|
  .seq (.op (.alu .wordSub 12 ![5,1])) (.op (.const 4 (.word r)))

theorem startCopy_spec (one : s.regs 1 = .inl 1) (size : s.regs 3 = .inl n)
    (base : s.regs 4 = .inl p) (count : s.regs 5 = .inl (k+1))
    (fit : k+1 < 2^w) (sep : p+n+(k+1)*n ≤ r) (room : r < 2^w) :
    ∃ t, Exec w (startCopy r) s t 4 ∧ Kernel.Bounds t ((k+1)*n) ∧
      t.regs 20 = .inl (p+n) ∧ t.regs 12 = .inl k ∧ t.regs 4 = .inl r ∧ t.mem = s.mem := by
  unfold startCopy
  exact ⟨_,thenDo 3 (exec_wordAdd base size (by omega)) <|
    thenDo 2 (exec_wordMul (i := k+1) (j := n) (by exact count) (by exact size) fit
      (by omega) (by omega)) <|
    thenDo 1 (exec_wordSub (i := k+1) (j := 1) (by exact count) (by exact one) fit (by omega))
      (exec_word room),⟨one,rfl⟩,rfl,rfl,rfl,rfl⟩

def copyTests (r : ℕ) : Block :=
  .seq (startCopy r) <| .seq (Kernel.copy 20) <| .seq (.op (.copy 6 4))
    (.op (.load 2 0))

theorem copyTests_spec (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (size : s.regs 3 = .inl N) (base : s.regs 4 = .inl p)
    (count : s.regs 5 = .inl (ps.length+1)) (stride : s.mem 0 = .inl N)
    (fit : ps.length+1 < 2^w) (sep : p+N+(ps.length+1)*N ≤ r) (room : r+(ps.length+1)*N < 2^w)
    (pos : 0 < r) (data : OutputsSlice s.mem (p+N) ((id::ps).flatMap (Refinement.row enumV))) :
    ∃ t, ExecWithin w (copyTests r) s t ((ps.length+1)*N*7+9) ∧
      Kernel.Bounds t N ∧ t.regs 0 = .inl 0 ∧ t.regs 12 = .inl ps.length ∧ t.regs 6 = .inl r ∧
      OutputsSlice t.mem r ((id::ps).flatMap (Refinement.row enumV)) ∧
      Kernel.Outside s t r ((ps.length+1)*N) := by
  obtain ⟨d,start,head,src,num,dest,mem⟩ := startCopy_spec one size base count fit sep (by omega)
  let cells := (id::ps).flatMap (Refinement.row enumV)
  have len : cells.length = (ps.length+1)*N :=
    Algebraic.Record.cells_length _ (Refinement.row_length enumV) _
  have valid : Algebraic.Record.Valid w cells := by
    intro v hv
    obtain ⟨P,_,hx⟩ := List.mem_flatMap.mp hv
    exact Refinement.row_valid enumV P (by omega) v hx
  obtain ⟨u,run,out,k,fr⟩ := Kernel.copySlice head dest src (by decide) (by omega : (ps.length+1)*N < 2^w)
    room.le (by omega) (.inl sep) len (by rw [mem]; exact data) valid
  have same : Kernel.Outside s u r ((ps.length+1)*N) := fun i hi =>
    (fr i hi).trans (congrFun mem _)
  have ptr := exec_copy (dst := 6) ((k 4 (by decide)).trans dest) (by omega : r < 2^w)
  have z0 := (k 0 (by decide)).trans ((Frame.saved start.within 0 (by rfl)).trans zero)
  have get := exec_read (s := u.set 6 (.inl r)) (addr := 0) (dst := 2) (v := .inl N)
    z0 ((same 0 (.inl pos)).trans stride) (Nat.two_pow_pos w) (decide_eq_true (by omega : N < 2^w))
  exact ⟨_,(start.seq (run.seq (ptr.seq get))).within.mono (by omega),
    ⟨(k 1 (by decide)).trans head.one,rfl⟩,z0,(k 12 (by decide)).trans num,rfl,out,same⟩

end GraphAlgorithms.Congestion.Network.Traversal

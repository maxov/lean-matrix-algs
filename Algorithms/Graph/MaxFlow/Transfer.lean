import Computation.Algebraic.CopyAt
import Algorithms.Graph.FairFlow.BuildLevels
import Algorithms.Graph.FairFlow.BuildInput

/-! Connect the refined partition table to the fair solver. The conversion
reads the rows in their stored order and numbers tests by level and vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
variable {w n k p q : ℕ} {s : Machine} {xs : Cells}

def transfer (q p n : ℕ) : Workspace.Program :=
  rename (Registers.initial (by decide : 7 ≤ 24+64)) (copyAt q p n)

theorem transfer_spec (one : 1 < 2^w) (hp : p+n < 2^w) (hq : q+n < 2^w)
    (safe : q+n ≤ p ∨ p ≤ q) (cells : OutputsSlice s.mem q xs)
    (len : xs.length = n) (valid : Record.Valid w xs) :
    ∃ t, ExecWithin w (transfer q p n) s t (7*n+7) ∧ OutputsSlice t.mem p xs ∧
      ∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a := by
  subst n
  let f := Registers.initial (by decide : 7 ≤ 24+64)
  obtain ⟨t,go,out,rest⟩ := copyAt_spec (s := view f s) (z := xs.get) one hp hq safe
    (fun i => cells _ i.isLt) (fun i => valid _ (List.get_mem ..))
  exact ⟨_,Registers.within f go.within,fun i h => out ⟨i,h⟩,rest⟩

def setup (n k q p : ℕ) : Block :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 2 (.word n))) <| .seq (.op (.const 4 (.word p))) <|
  .seq (.op (.const 5 (.word q))) <| .seq (.op (.const 6 (.word 1))) <|
  .seq (.op (.const 7 (.word p))) <| .seq (.op (.const 12 (.word k)))
    (.op (.const 14 (.word (k*n+1))))

theorem setup_spec (d : D) (room : p+(k+1)*(n+1) < 2^w) (before : q+k*n ≤ p) :
    ∃ z, Exec w (setup n k q p) d z 9 ∧ Levels.Cursor n 1 p q p k z ∧
      z.regs 14 = .inl (k*n+1) ∧ z.mem = d.mem := by
  rw [Nat.succ_mul,Nat.mul_succ] at room
  have one : 1 < 2^w := by omega
  have ptr : p < 2^w := by omega
  refine ⟨_,thenDo 8 (exec_word (Nat.two_pow_pos _)) <| thenDo 7 (exec_word one) <|
    thenDo 6 (exec_word (by omega : n < 2^w)) <| thenDo 5 (exec_word ptr) <|
    thenDo 4 (exec_word (by omega : q < 2^w)) <| thenDo 3 (exec_word one) <|
    thenDo 2 (exec_word ptr) <| thenDo 1 (exec_word (by omega : k < 2^w))
      (exec_word (by omega : k*n+1 < 2^w)),⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def convert (n k q p : ℕ) : Workspace.Program :=
  rename (localReg 64) (.seq (setup n k q p) Levels.table)

def conversionTime (n k : ℕ) := 9 + (k*(n*8+12)+n*6+9)

open LevelOrder
variable {V : Type} [Fintype V] [DecidableEq V] {ps : List (V → V)}
local notation "N" => Fintype.card V

theorem convert_spec (len : ps.length = k) (room : p+(k+1)*(N+1) < 2^w)
    (before : q+k*N ≤ p)
    (rows : OutputsSlice s.mem q (ps.flatMap (Refinement.row (Fintype.equivFin V)))) :
    ∃ t, ExecWithin w (convert N k q p) s t (conversionTime N k) ∧
      OutputsSlice t.mem p (Balance.queryCells (layers ps)) ∧
      ∀ a, a < p ∨ p+(k+1)*(N+1) ≤ a → t.mem a = s.mem a := by
  obtain ⟨d,init,h,tag,mem⟩ := setup_spec (view (localReg 64) s) room before
  have num : (arrays ps).length = k := by simp [arrays,len]
  rw [← num] at h tag
  obtain ⟨z,run,_,out,keep⟩ := Levels.table_spec (w := w) (arrays ps) h tag
    (by rw [num]; exact room) (by rw [num]; exact before)
    (by rw [mem,arrays,List.flatMap_map]; exact rows)
  rw [num] at run keep
  rw [show (arrays ps).length = ps.length by simp [arrays],← query_rows] at out
  exact ⟨_,Registers.within (localReg 64) (init.within.seq run),out,
    fun a ha => (keep a ha).trans (congrFun mem a)⟩

end GraphAlgorithms.Congestion.Network.MaxFlow

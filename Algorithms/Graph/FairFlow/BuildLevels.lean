import Algorithms.Graph.Congestion.Refinement
import Algorithms.Graph.FairFlow.LevelOrder
import Algorithms.Matrix.Indexed.LevelScan
import Algorithms.Machine.Algebraic.Checked
import Algorithms.Machine.RAM.Counted

/-! A single pass from the generated partition arrays through refinement
to the exact owner page required by the terminal-independent query. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {n m w : ℕ} {s : D}

def setup : Block :=
  .seq (.op (.load 12 1)) <| .seq (.op (.alu .wordAdd 12 ![12,1])) <|
  .seq (.op (.alu .wordSub 14 ![7,1])) <| .seq (.op (.copy 4 7)) <|
  .seq (.op (.copy 5 6)) (.op (.copy 6 1))

theorem setup_spec (h : Refinement.Head n (Refinement.scratch n m) w 0 2 s)
    (count : s.mem 1 = .inl m)
    (room : Refinement.scratch n m < 2^w) (small : m+1 < 2^w) :
    ∃ d, Exec w setup s d 6 ∧
      Levels.Cursor n 1 (Refinement.scratch n m) 2 (Refinement.scratch n m) (m+1) d ∧
      d.regs 14 = .inl ((m+1)*n+1) ∧ d.mem = s.mem := by
  have a : 2 ≤ Refinement.scratch n m := by unfold Refinement.scratch; omega
  have eq : Refinement.scratch n m - 1 = (m+1)*n+1 := by
    rw [Refinement.scratch,Nat.succ_mul]; omega
  unfold setup
  refine ⟨_,thenDo 5 (exec_read (a := 1) (v := .inl m) ?_ count (by omega)
    (decide_eq_true (by omega : m < 2^w))) <|
    thenDo 4 (exec_wordAdd (u := m) (v := 1) ?_ ?_ small) <|
    thenDo 3 (exec_wordSub (i := Refinement.scratch n m) (j := 1) ?_ ?_ room (by omega)) <|
    thenDo 2 (exec_copy (n := Refinement.scratch n m) ?_ room) <|
    thenDo 1 (exec_copy (n := 2) ?_ (by omega)) (exec_copy (n := 1) ?_ (by omega)),
    ⟨⟨h.one,h.len⟩,h.zero,rfl,rfl,rfl,h.table,rfl⟩,?_,rfl⟩
  all_goals first | rfl | exact h.one | exact h.table | exact h.here | rw [← eq]; rfl

def program : Block := .seq Refinement.program (.seq setup Levels.table)

def time (n m : ℕ) := m*(32*n+24)+14*n+36

def limit (n m : ℕ) := Refinement.scratch n m + max (n*n) ((m+2)*(n+1))

def Run (P : V → V) (ps : List (V → V)) (w : ℕ) :=
  let e := Fintype.equivFin V
  let xs := Refinement.cells e ps.length (P :: ps)
  let ys := Balance.queryCells (layers (concreteLevels e P ps))
  let T := time (Fintype.card V) ps.length
  InputFits w xs ∧ (∃ j, ExecutesSlice w (program.program 7) (.initList (.inl 0) xs) ys j ∧
    j ≤ T+1) ∧ ∀ fuel, Clock.Space w (program.program 7) fuel (.initList (.inl 0) xs) T

theorem write_spec {q p : ℕ} (P : V → V) (ps : List (V → V))
    (cur : Levels.Cursor (Fintype.card V) 1 p q p (ps.length+1) s)
    (val : s.regs 14 = .inl ((ps.length+1)*Fintype.card V+1))
    (room : p+(ps.length+2)*(Fintype.card V+1) < 2^w)
    (before : q+(ps.length+1)*Fintype.card V ≤ p)
    (data : OutputsSlice s.mem q ((concreteLevels (Fintype.equivFin V) P ps).flatMap
      (Refinement.row (Fintype.equivFin V)))) :
    ∃ t, ExecWithin w Levels.table s t ((ps.length+1)*(Fintype.card V*8+12)+Fintype.card V*6+9) ∧
      t.regs 7 = .inl p ∧ OutputsSlice t.mem p
        (Balance.queryCells (layers (concreteLevels (Fintype.equivFin V) P ps))) ∧
      Kernel.Outside s t p ((ps.length+2)*(Fintype.card V+1)) := by
  let qs := concreteLevels (Fintype.equivFin V) P ps
  have len : qs.length = ps.length+1 :=
    (concreteLevels_same _ P ps).length_eq.symm.trans (levels_length P ps)
  have num : (arrays qs).length = ps.length+1 := by simp [arrays,len]
  rw [← num] at cur val
  obtain ⟨t,write,start,table,fr⟩ := Levels.table_spec (w := w) (arrays qs) cur val
    (by rw [num]; exact room) (by rw [num]; exact before) (by
      rw [arrays,List.flatMap_map]
      exact data)
  rw [num] at write fr
  rw [← len] at num
  rw [num,← query_rows] at table
  exact ⟨t,write,start,table,fr⟩

theorem program_spec (P : V → V) (ps : List (V → V)) (zero : s.regs 0 = .inl 0)
    (src : OutputsSlice s.mem 0 (Refinement.cells (Fintype.equivFin V) ps.length (P :: ps)))
    (room : limit (Fintype.card V) ps.length < 2^w) :
    ∃ t, ExecWithin w program s t (time (Fintype.card V) ps.length) ∧
      t.regs 7 = .inl (Refinement.scratch (Fintype.card V) ps.length) ∧
      OutputsSlice t.mem (Refinement.scratch (Fintype.card V) ps.length)
        (Balance.queryCells (layers (concreteLevels (Fintype.equivFin V) P ps))) := by
  let e := Fintype.equivFin V
  have le : ps.length+2 ≤ (ps.length+2)*(Fintype.card V+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold limit at room
  have small : ps.length+1 < 2^w := by omega
  obtain ⟨d,scan,h,out⟩ := Refinement.program_spec e P ps zero src
    (by omega : ps.length < 2^w) (by omega)
  rw [Refinement.cells,outputsSlice_cons,outputsSlice_cons] at out
  obtain ⟨z,init,cur,val,mem⟩ := setup_spec h out.2.1 (by omega) small
  obtain ⟨t,write,start,table,_⟩ := write_spec (w := w) P ps cur val (by omega)
    (by rw [Refinement.scratch,Nat.succ_mul]; omega) (by rw [mem]; exact out.2.2)
  exact ⟨t,(scan.seq (init.within.seq write)).mono (le_of_eq (by unfold time; ring)),start,table⟩

theorem run (P : V → V) (ps : List (V → V)) (wide : 8 ≤ w)
    (room : limit (Fintype.card V) ps.length < 2^w) : Run P ps w := by
  have pc : program.size < 2^w :=
    lt_of_lt_of_le (by decide : program.size < 2^8) (Nat.pow_le_pow_right (by decide) wide)
  let e := Fintype.equivFin V
  let qs := concreteLevels e P ps
  have len : qs.length = ps.length+1 :=
    (concreteLevels_same e P ps).length_eq.symm.trans (levels_length P ps)
  obtain ⟨t,go,ret,out⟩ := program_spec P ps rfl (initial_slice _) room
  unfold limit at room
  have bound := le_max_right (Fintype.card V*Fintype.card V) ((ps.length+2)*(Fintype.card V+1))
  have le : ps.length+2 ≤ (ps.length+2)*(Fintype.card V+1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨Refinement.fits _ _ rfl (by omega) (by omega),
    checkedCells (Clock.Checked.of_within go) pc ret (by omega) ?_ out ?_⟩
  · rw [Balance.query_length,Fintype.card_fin]
    change Refinement.scratch _ _ + (qs.length+1)*_ ≤ _
    rw [len,show ps.length+1+1 = ps.length+2 by rfl]
    omega
  apply Boundary.labels_valid
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  change qs.length*Fintype.card V+1 < _
  rw [len,Nat.succ_mul]
  unfold Refinement.scratch at room
  omega

end GraphAlgorithms.Congestion.Network.LevelOrder

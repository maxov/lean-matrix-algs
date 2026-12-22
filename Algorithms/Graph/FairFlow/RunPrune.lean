import Algorithms.Graph.FairFlow.OpenPrune

/-! Execute the entire pruning scan in regional order. Inputs beyond the
workspace hold immutable labels followed by per-vertex block capacities. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {b w z q r : ℕ} {s : D} {ps : List (V → V)} {A R : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

structure TestTables (G : Network V E) (ps : List (V → V)) (r w : ℕ)
    (mem : ℕ → ℕ ⊕ ℝ) : Prop where
  fit : r+(ps.length+1)*N+(ps.length+1)*N < 2^w
  labels : OutputsSlice mem r ((tests G ps).flatMap Mark.Batch.ids)
  caps : OutputsSlice mem (r+(ps.length+1)*N) ((tests G ps).flatMap Mark.Batch.caps)

theorem TestTables.keep {mem other : ℕ → ℕ ⊕ ℝ} (h : TestTables G ps r w mem)
    (same : ∀ j, r ≤ j → other j = mem j) : TestTables G ps r w other :=
  ⟨h.fit,Algebraic.Record.keepSlice h.labels (fun j hj _ => same j hj),
    Algebraic.Record.keepSlice h.caps (fun j hj _ => same j (by omega))⟩

def runPrune (b r : ℕ) : Block := .seq (openPrune b r) Mark.scanSelected

theorem runPrune_spec (b : ℕ) (table : TestTables G ps r w s.mem)
    (head : Kernel.Bounds s A.card) (size : s.regs 3 = .inl N)
    (levels : s.regs 5 = .inl (ps.length+1)) (addr : s.regs 14 = .inl q)
    (base : s.regs 22 = .inl z) (zero : s.regs 0 = .inl 0) (stride : s.mem 0 = .inl N)
    (pos : 0 < A.card) (low : q+A.card ≤ z) (space : z+4*A.card+N ≤ r)
    (keys : OutputsSlice s.mem q (vertices enumV A))
    (mass : OutputsSlice s.mem z (column A (G.trimSupply A R)))
    (prev : OutputsSlice s.mem (z+A.card) (flags A R)) :
    ∃ t, ExecWithin w (runPrune b r) s t ((ps.length+1)*(60*A.card+38)+14) ∧
      OutputsSlice t.mem (z+A.card) (flags A (G.pruned ps b A R)) ∧
      (∀ j, j < z+A.card ∨ z+4*A.card+N ≤ j → t.mem j = s.mem j) := by
  have fit := table.fit
  have sub := card_le_univ A
  have ct : ps.length+1 < 2^w := by
    have := Nat.le_mul_of_pos_right (ps.length+1) (pos.trans_le sub)
    omega
  obtain ⟨d,setup,ptr,left,ids,cap,ret,dst,tot,scale,unit,mem⟩ :=
    openPrune_spec b head size levels addr base pos ct (by omega) (by omega) fit
  have saved := Frame.saved setup.within
  have sz := Fintype.card_coe A
  have len := tests_length G ps
  have cursor : Mark.Cursor w (z+4*A.card+N) (tests G ps) d := by
    refine ⟨(saved 0 (by rfl)).trans zero,(congrFun mem 0).trans stride,
      by rw [len]; exact left,by rw [len]; exact ct,r,r+(ps.length+1)*N,ids,cap,
      space,by omega,by rw [len]; omega,by rw [len]; exact fit,
      by rw [mem]; exact table.labels,by rw [mem]; exact table.caps⟩
  let f := z+A.card-1
  have eq : f+1 = z+A.card := by unfold f; omega
  have sel : Mark.Selection (selection A) q z f (z+A.card+A.card) (z+4*A.card)
      (COO.pack A (G.trimSupply A R) ∘ physical A) (pruneScale b) d := by
    refine ⟨⟨(saved 1 (by rfl)).trans head.one,by rw [sz]; exact (saved 2 (by rfl)).trans head.len⟩,
      ptr,by rw [sz]; exact dst,by rw [show z+4*A.card = z+A.card+A.card+A.card+A.card by omega]; exact tot,
      (saved 22 (by rfl)).trans base,ret,scale,unit,?_,?_⟩
    · exact selection_keys A (by rw [mem]; exact keys)
    exact (column_iff _).mp (by rw [mem]; exact mass)
  have bits : Holds d (f+1) (Congestion.selected A R ∘ physical A) := by
    rw [eq]
    exact (column_iff _).mp (by rw [mem]; exact prev)
  obtain ⟨t,go,out,safe⟩ := Mark.scanSelected_spec sel cursor bits
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [len,sz] at go
  rw [tests_result,eq] at out
  refine ⟨t,(setup.within.seq go).mono (by omega),(column_iff _).mpr out,?_⟩
  intro j hj
  exact (safe j (by omega) (by omega)).trans (congrFun mem j)

end GraphAlgorithms.Congestion.Network.Traversal

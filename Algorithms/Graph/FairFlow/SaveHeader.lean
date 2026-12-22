import Algorithms.Graph.FairFlow.BuildTables
import Algorithms.Machine.Record.WithSaved

/-! Save the traversal header immediately before the global test tables
and restore it after construction. These three cells can be reused by
the next regional game. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {ps : List (V → V)} {b : ℕ}

def saveHeader (r : ℕ) : Block :=
  .seq (.op (.const 6 (.word (r-3)))) <|
  Algebraic.Record.withSaved 6 1 [2,15,16] (.seq (buildTables r) (.op (.const 6 (.word r))))

theorem WeightInput.saveHeader (h : WeightInput G enumV q a p w s) (adj : G.Adjacency q)
    (head : Header (layout N b (p+N+N) ps.length) s)
    (pos : 0 < N) (low : 3 ≤ a) (space : p+N+N+ps.length*N+N+3 ≤ r)
    (dep : depth b < 2^w) (room : testLimit r (ps.length+1) N < 2^w)
    (data : OutputsSlice s.mem (p+N) ((id::ps).flatMap (Refinement.row enumV))) :
    ∃ t, ExecWithin w (Traversal.saveHeader r) s t (testTime N (Fintype.card E) ps.length+14) ∧
      Header (layout N b (p+N+N) ps.length) t ∧ TestTables G ps r w t.mem ∧
      (∀ i, i < r-3 ∨ testLimit r (ps.length+1) N ≤ i → t.mem i = s.mem i) := by
  have lo : r ≤ testLimit r (ps.length+1) N :=
    le_trans (by omega : r ≤ r+(ps.length+1)*N+N*N) (le_max_left ..)
  have fit := lo.trans_lt room
  have openPtr := exec_word (s := s) (dst := 6) (by omega : r-3 < 2^w)
  let v := s.set 6 (.inl (r-3))
  have valid : Algebraic.Record.Valid w (([2,15,16] : List Reg).map v.regs) := by
    change Algebraic.Record.Valid w [s.regs 2,s.regs 15,s.regs 16]
    rw [head.size,head.depth,head.base]
    simp [Algebraic.Record.Valid,layout,admissible,dep]
    omega
  let Q (d : D) := d.regs 0 = .inl 0 ∧ d.regs 1 = .inl 1 ∧ TestTables G ps r w d.mem ∧
    ∀ i, i < r-3 ∨ testLimit r (ps.length+1) N ≤ i → d.mem i = s.mem i
  obtain ⟨t,go,_,regs,d,⟨zero,one,tables,keep⟩,fr⟩ := Algebraic.Record.withSavedAt_spec
    (s := v) (w := w) (ptr := 6) (one := 1) (p := r-3)
    (body := .seq (Traversal.buildTables r) (.op (.const 6 (.word r))))
    (b := testTime N (Fintype.card E) ps.length+1)
    [2,15,16] rfl head.one (by decide) (by decide) (by decide) (by decide)
    (by simp; omega) valid Q (by
      intro u ptr push
      have same (i) (hi : i < r-3 ∨ r ≤ i) : u.mem i = s.mem i :=
        push.mem i (by simp; omega)
      have start : Header (layout N b (p+N+N) ps.length) u :=
        ⟨(push.reg 0 (by decide)).trans head.zero,(push.reg 1 (by decide)).trans head.one,
         (push.reg 2 (by decide)).trans head.size,(push.reg 15 (by decide)).trans head.depth,
         (push.reg 16 (by decide)).trans head.base⟩
      have rows := Algebraic.Record.keepSlice (other := u.mem) data (by
        intro i _ hi
        rw [Algebraic.Record.cells_length _ (Refinement.row_length _),List.length_cons,Nat.succ_mul] at hi
        exact same i (by omega))
      obtain ⟨z,run,result,rest⟩ := (h.keep (t := u) (fun i hi => same i (by omega))).buildTables
        adj start pos low (by omega) room rows
      have done := exec_word (s := z) (dst := 6) fit
      have k := Frame.saved run
      refine ⟨z.set 6 (.inl r),run.seq done.within,?_,k 1 (by rfl),fun i hi hj => rest i (by simp at hj; omega),
        (k 0 (by rfl)).trans start.zero,(k 1 (by rfl)).trans start.one,result,
        fun i hi => (rest i (by omega)).trans (same i (by omega))⟩
      rw [ptr,show r-3+([2,15,16] : List Reg).length = r by simp; omega]
      rfl)
  have restored := List.map_eq_map_iff.mp regs
  refine ⟨t,(openPtr.within.seq go).mono (by simp; omega),
    ⟨(fr.reg 0 (by decide)).trans zero,(fr.reg 1 (by decide)).trans one,
      (restored 2 (by decide)).trans head.size,(restored 15 (by decide)).trans head.depth,
      (restored 16 (by decide)).trans head.base⟩,by rw [fr.mem_eq]; exact tables,
      fun i hi => (congrFun fr.mem_eq i).trans (keep i hi)⟩

end GraphAlgorithms.Congestion.Network.Traversal

import Algorithms.Graph.FairFlow.BuildRows
import Algorithms.Graph.FairFlow.DrawHeader

/-! The deterministic continuation of the online sampler. The machine
reuses all graph cells and bits in place and consumes only the registers
guaranteed by the sampler. Its first three memory words are scratch. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} {b q w n m a p H endAt : ℕ} {s t : Data real 25}
local notation "K" => confidence b b
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {tape : Tape V b (confidence b b)}
    {order : Fin m ≃ E} {game : Block}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def directory (q b n : ℕ) := q+signCount b n+3
def rowsAt (q b n m : ℕ) := Incidences.limit (directory q b n) n m+n
def resumeRows (code : Code real 25) : Code real 25 := .seq decode (.seq header code)

def afterSampling (game : Block) := resumeRows (fromGraph game)

theorem BuildRows.afterSampling {code : Code real 25}
    (run : BuildRows G order b q (directory q b N) w H endAt code)
    (measured : G.measuredCalls b tape)
    (ptr : SignPointers p q (signCount b N) (view (localReg 1) s))
    (bits : s.mem p = .inl b) (size : s.mem (p+1) = .inl N) (len : s.mem (p+3) = .inl m)
    (edges : OutputsSlice s.mem (edgeBase p m) (G.indexedBy order).cells)
    (signs : Table (view (localReg 1) s) q tape)
    (sep : edgeBase p m+3*m+3 ≤ q) (pos : 0 < b)
    (limit : bound (rowsAt q b N m+N) N b ≤ endAt) (room : endAt < 2^w) :
    letI : FairRoutine V E := computedRoutine b
    ∃ t, ExecWithin w (resumeRows code) s t (graphCost N m b H+23) ∧
      OutputsSlice t.mem (rowsAt q b N m)
        ((id::(G.generate b K tape).1).flatMap (Refinement.row enumV)) ∧
      t.regs 24 = .inl 0 ∧
      Locations N (directory q b N) (Incidences.limit (directory q b N) N m) t ∧
      t.mem (directory q b N-2) = .inl (depth b) ∧
      ∀ j, 3 ≤ j → j < q+signCount b N ∨ endAt ≤ j → t.mem j = s.mem j := by
  let _ : FairRoutine V E := computedRoutine b
  have top := limit
  unfold bound rowsAt Incidences.limit directory depth at top
  obtain ⟨d,read,h,mem⟩ := decode_spec ptr bits size len (by omega)
    (by omega : q+signCount b N < 2^w) (by omega) (by omega)
  obtain ⟨z,write,input,count,out,fr⟩ := header_spec h pos (by omega : q+signCount b N+3 < 2^w)
    (by unfold depth; omega)
  have keep (j) (lt : j < q+signCount b N) : z.mem j = s.mem j :=
    (fr _ (.inl lt)).trans (congrFun mem _)
  have data : Draws q (directory q b N) tape (view (localReg 1) z) := by
    refine ⟨by omega,rfl,?_,?_⟩
    · intro i j r v
      have le := (signAddr enumV i j r v).isLt
      exact (keep _ (by omega)).trans (signs i j r v)
    rw [directory,Nat.add_sub_cancel]
    exact out
  have arr : OutputsSlice z.mem (edgeBase p m) (G.indexedBy order).cells := by
    apply Algebraic.Record.keepSlice edges
    intro j _ hj
    rw [Graph.cells_length] at hj
    exact keep _ (by omega)
  obtain ⟨t,go,result,last,loc,rest⟩ := run measured data input arr count sep (by omega)
  refine ⟨_,(read.within.seq (write.within.seq go)).mono (by omega),result,last,loc,?_,?_⟩
  · rw [show directory q b N-2 = q+signCount b N+1 by unfold directory; omega,
      rest _ (by omega) (.inl (by unfold directory; omega))]
    exact out 1 (by simp [metadata])
  intro j lo hj
  exact (rest j lo (by unfold directory; omega)).trans
    ((fr _ (by omega)).trans (congrFun mem _))

theorem LocalMask.afterSampling (run : LocalMask G order b q (directory q b N) w H endAt game)
    (measured : G.measuredCalls b tape)
    (ptr : SignPointers p q (signCount b N) (view (localReg 1) s))
    (bits : s.mem p = .inl b) (size : s.mem (p+1) = .inl N) (len : s.mem (p+3) = .inl m)
    (edges : OutputsSlice s.mem (edgeBase p m) (G.indexedBy order).cells)
    (signs : Table (view (localReg 1) s) q tape)
    (sep : edgeBase p m+3*m+3 ≤ q) (pos : 0 < b)
    (limit : bound (rowsAt q b N m+N) N b ≤ endAt) (room : endAt < 2^w) :
    letI : FairRoutine V E := computedRoutine b
    ∃ t, ExecWithin w (Traversal.afterSampling game) s t (graphCost N m b H+23) ∧
      OutputsSlice t.mem (rowsAt q b N m)
        ((id::(G.generate b K tape).1).flatMap (Refinement.row enumV)) ∧
      t.regs 24 = .inl 0 ∧
      Locations N (directory q b N) (Incidences.limit (directory q b N) N m) t ∧
      t.mem (directory q b N-2) = .inl (depth b) ∧
      ∀ j, 3 ≤ j → j < q+signCount b N ∨ endAt ≤ j → t.mem j = s.mem j :=
  (run.buildRows limit room).afterSampling measured ptr bits size len edges signs sep pos limit room

end GraphAlgorithms.Congestion.Network.Traversal

import Algorithms.Graph.Congestion.Split
import Algorithms.Graph.Congestion.Theory.PaddedSplit
import Algorithms.Graph.FairFlow.BeginGame
import Algorithms.Matrix.Order.MaskedSplit
import Algorithms.Matrix.Order.SplitOrder

/-! Compute the actual source side in regional order. Both the projection
and the active column are read directly from the game state. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Tournament Finset RAMLib
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A W : Finset V}
    {p d : V → ℝ} {q z r u w : ℕ} {s : D}

def gameSide (W : Finset V) (d p : V → ℝ) :=
  (splitMeter W (masked W d) (masked W p)).1.2

theorem splitColumn_spec (sub : W ⊆ A)
    (nn : ∀ v ∈ W, 0 ≤ d v) (pos : 0 < ∑ v ∈ W, d v)
    (h : Kernel.Bounds s A.card) (zero : s.regs 0 = .inl 0)
    (out : s.regs 22 = .inl z) (mask : s.regs 23 = .inl u)
    (src : s.regs 5 = .inl q) (key : s.regs 18 = .inl r)
    (ml : u+A.card ≤ z) (dl : q+A.card ≤ z) (xl : r+A.card ≤ z) (room : z+6*A.card+1 < 2^w)
    (mv : OutputsSlice s.mem u (flags A W)) (dv : OutputsSlice s.mem q (column A d))
    (xv : OutputsSlice s.mem r (column A p)) :
    ∃ t, ExecWithin w maskedSplit s t (maskedTime A.card) ∧
      OutputsSlice t.mem z (flags A (gameSide W d p)) ∧ Kernel.Outside s t z (6*A.card+1) := by
  let e := physical A
  let f := masked W d
  have mass : 0 < ∑ v ∈ W, f v := by simpa [f,masked] using pos
  have off (v) (_ : v ∈ A) (hv : v ∉ W) : f v = 0 := by simp [f,masked,hv]
  have nonneg (v) (_ : v ∈ A) : 0 ≤ f v := by
    unfold f masked
    split
    · exact nn v ‹_›
    exact le_rfl
  have total : 0 < ∑ v ∈ A, f v := by rwa [← sum_subset sub off]
  have eq : (Congestion.selected A W ∘ e) * (COO.pack A d ∘ e) = COO.pack A f ∘ e := by
    funext i
    simp [Congestion.selected,COO.pack,f,masked,ite_mul]
  have packed (i) : 0 ≤ COO.pack A f i := nonneg _ (A.equivFin.symm i).property
  have hp : 0 < ∑ i, COO.pack A f i := by rwa [COO.sum_pack]
  have sz := Fintype.card_coe A
  obtain ⟨t,go,res,fr⟩ := maskedSplit_spec (n := Fintype.card ↥A) (w := w)
    (m := Congestion.selected A W ∘ e) (x := COO.pack A p ∘ e) (d := COO.pack A d ∘ e)
    (by rwa [sz]) zero out mask src key (by omega) (by omega) (by omega) (by omega)
    ((column_iff _).mp mv) ((column_iff _).mp dv) ((column_iff _).mp xv)
    (by rw [eq]; exact fun i => packed (e i))
    (by rw [eq]; rwa [show ∑ i, (COO.pack A f ∘ e) i = ∑ i, COO.pack A f i from Equiv.sum_comp e _])
  have same : (splitMeter A f p).1.2 ∩ W = gameSide W d p :=
    splitMeter_padding sub off (fun v hv => by simp [masked,hv])
      (fun v hv => nonneg v (sub hv)) mass
  rw [eq,splitMask_reindex e _ packed hp,split_pack nonneg total] at res
  rw [sz] at go fr
  refine ⟨t,go,?_,fr⟩
  rw [← same,flags,column_iff]
  have prod (L : Finset V) : (Congestion.selected A W ∘ e) * (Congestion.selected A L ∘ e) =
      Congestion.selected A (L ∩ W) ∘ e := by
    funext i
    simp [Congestion.selected,COO.pack,ite_and]
  rw [prod] at res
  exact res

end GraphAlgorithms.Congestion.Network.Traversal

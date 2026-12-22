import Algorithms.Graph.FairFlow.EmitOrdinary
import Algorithms.Graph.FairFlow.StarAddresses

/-! Append ordinary arcs and all three columns of spokes to the
solver's record area. The final cursor also specifies the live
edge count, so no counting pass is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {A : Finset V} {c : Option Bool → V → ℝ} {j z : ℕ} {i : Option Bool}
variable {trim : Bool}
variable [Fintype E] {k : ℕ}
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)

def emitArcs (trim : Bool) : Block :=
  .seq emitOrdinary (.seq (starAddresses trim) emitStars)

def arcTime (G : Network V E) (A U : Finset V) := G.regionSize U*22+A.card*54+25

theorem EdgeInput.arcs (h : EdgeInput G ord U a q s) (sub : U ⊆ A)
    (cur : s.regs 3 = .inl k) (stop : s.regs 7 = .inl (k+U.card)) (ptr : s.regs 4 = .inl p)
    (len : s.regs 23 = .inl A.card) (keys : s.regs 14 = .inl j) (first : s.regs 15 = .inl z)
    (count : s.regs 21 = .inl U.card)
    (selected : OutputsSlice s.mem k (Network.vertices enumV U))
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (spokes : SpokesOn A U c (positions trim z A.card) s.mem)
    (fit : N+2 < 2^w) (space : pool ≤ q) (low : q+N ≤ p) (sep : k+U.card ≤ p)
    (src : j+A.card ≤ p) (cols : z+3*A.card ≤ p)
    (room : p+(arcRecords G U c).length < 2^w) :
    ∃ t, ExecWithin w (emitArcs trim) s t (arcTime G A U) ∧
      t.regs 4 = .inl (p+(arcRecords G U c).length) ∧
      OutputsSlice t.mem p (arcRecords G U c) ∧ Outside s t p (arcRecords G U c).length := by
  simp only [arcRecords,List.flatMap_append,List.length_append,← Nat.add_assoc] at room ⊢
  obtain ⟨u,go,_,pos,data,fr⟩ := h.ordinary (w := w) cur stop ptr (by omega) space low sep (by omega) selected
  have reg := Frame.saved go
  obtain ⟨d,init,mem,size,base,ptrs⟩ := starAddresses_spec trim ((reg 23 rfl).trans len)
    ((reg 14 rfl).trans keys) ((reg 15 rfl).trans first) (by omega : j < 2^w) (by omega)
  have below (x : ℕ) (hx : x < p) : d.mem x = s.mem x :=
    (congrFun mem _).trans (fr _ (.inl hx))
  have keep := Frame.savedList (go.seq init.within) [1,5,11,12,21] (by cases trim <;> rfl)
  have weights (i) := (positions_le trim z A.card i).trans cols
  have start : StarInput A U q j c (positions trim z A.card) d := by
    refine ⟨⟨h.toMapping.keep (fun i hi => keep i (by simp at hi ⊢; tauto))
      (fun _ _ hi => below _ (by omega)),size,base,Algebraic.Record.keepSlice parent ?_⟩,
      (keep 21 (by decide)).trans count,ptrs,spokes.keep ?_⟩
    · rw [vertices_length]
      exact fun _ _ hi => below _ (by omega)
    exact fun i _ _ hi => below _ (hi.trans_le (weights i))
  obtain ⟨t,write,_,last,out,safe⟩ := emitStars_spec sub fit low src weights room _ _
    (Nat.le_add_right ..) le_rfl start ((Frame.saved init.within 4 (by cases trim <;> rfl)).trans pos)
  refine ⟨t,(go.seq (init.within.seq write)).mono (by unfold arcTime; omega),last,
    joinSlices (Algebraic.Record.keepSlice data (fun x _ hi =>
      (safe x (.inl hi)).trans (congrFun mem _))) out,?_⟩
  intro x hx
  exact (safe x (by omega)).trans ((congrFun mem _).trans (fr _ (by omega)))

end GraphAlgorithms.Congestion.Network.Regional

import Algorithms.Graph.FairFlow.OpenArcs
import Algorithms.Graph.FairFlow.ClearSelected
import Algorithms.Graph.FairFlow.EmitArcs

/-! Use the hierarchy's existing incidence lists and label scratch
to generate the full graph stream. The label table is restored
before the caller regains control. -/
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

def withIndices (body : Block) : Block :=
  .seq openArcs (.seq body clearSelected)

theorem ArcInput.withIndices {body : Block} {fee : ℕ} {xs : Cells}
    (h : ArcInput s pool a k p N A.card) (edges : IndexedWeights G ord a w s)
    (num : s.regs 20 = .inl U.card) (selected : OutputsSlice s.mem k (Network.vertices enumV U))
    (fit : N+2 < 2^w) (gap : pool+N ≤ k) (sep : k+U.card ≤ p) (room : p+xs.length < 2^w)
    (fixed : ([1,5,12,13,21] : List Reg).all fun i =>
      body.ops.all (fun o => decide (Frame.destination o ≠ some i)))
    (step : ∀ u, ExecWithin w openArcs s u (U.card*8+12) → EdgeInput G ord U a pool u →
      u.regs 3 = .inl k → u.regs 7 = .inl (k+U.card) → u.regs 4 = .inl p →
      u.regs 23 = .inl A.card → u.regs 21 = .inl U.card →
      OutputsSlice u.mem k (Network.vertices enumV U) → (∀ x, pool+N ≤ x → u.mem x = s.mem x) →
      ∃ d, ExecWithin w body u d fee ∧ d.regs 4 = .inl (p+xs.length) ∧
        OutputsSlice d.mem p xs ∧ Outside u d p xs.length) :
    ∃ t, ExecWithin w (Regional.withIndices body) s t (fee+U.card*16+21) ∧
      t.regs 4 = .inl (p+xs.length) ∧ t.regs 21 = .inl U.card ∧
      OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  obtain ⟨u,init,ready,cur,stop,ptr,len,count,fr⟩ := h.openArcs_spec edges num selected
    (by omega) (card_le_univ A) gap sep (by omega)
  have keep (x : ℕ) (hx : pool+N ≤ x) : u.mem x = s.mem x :=
    fr x (fun mem => (SparseCopy.targets_bounds mem).2.not_ge hx)
  have input := Algebraic.Record.keepSlice selected (other := u.mem)
    (fun x lo _ => keep x (by omega))
  obtain ⟨d,run,endAt,out,safe⟩ := step u init ready cur stop ptr len count input keep
  have reg := Frame.savedList run [1,5,12,13,21] fixed
  obtain ⟨t,clear,last,size,reset,rest⟩ := clearSelected_spec
    ((reg 1 (by decide)).trans ready.one) endAt ((reg 5 (by decide)).trans ready.base)
    ((reg 12 (by decide)).trans ready.size)
    ((reg 13 (by decide)).trans ((Frame.saved init 13 rfl).trans h.keys))
    ((reg 21 (by decide)).trans count) gap (by omega) room
    (Algebraic.Record.keepSlice input (by
      intro x _ hi
      rw [vertices_length] at hi
      exact safe x (by omega)))
  refine ⟨t,(init.seq (run.seq clear)).mono (by omega),last,size,
    Algebraic.Record.keepSlice out ?_,?_⟩
  · intro x lo _
    exact rest x (fun mem => by have := SparseCopy.targets_bounds mem; omega)
  intro x hx
  exact SparseCopy.restored edges.blank reset
    (fun off => (rest x off).trans ((safe x hx).trans (fr x off)))

def generateArcs (trim : Bool) : Block :=
  withIndices (emitArcs trim)

def generateTime (G : Network V E) (A U : Finset V) := arcTime G A U+U.card*16+21

theorem ArcInput.generate (h : ArcInput s pool a k p N A.card) (sub : U ⊆ A)
    (edges : IndexedWeights G ord a w s) (num : s.regs 20 = .inl U.card)
    (keys : s.regs 14 = .inl j) (first : s.regs 15 = .inl z)
    (selected : OutputsSlice s.mem k (Network.vertices enumV U))
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (spokes : SpokesOn A U c (positions trim z A.card) s.mem)
    (fit : N+2 < 2^w) (gap : pool+N ≤ k) (sep : k+U.card ≤ p)
    (below : pool+N ≤ j) (src : j+A.card ≤ p) (pad : pool+N ≤ z) (cols : z+3*A.card ≤ p)
    (room : p+(arcRecords G U c).length < 2^w) :
    ∃ t, ExecWithin w (generateArcs trim) s t (generateTime G A U) ∧
      t.regs 4 = .inl (p+(arcRecords G U c).length) ∧ t.regs 21 = .inl U.card ∧
      OutputsSlice t.mem p (arcRecords G U c) ∧ Outside s t p (arcRecords G U c).length := by
  apply h.withIndices (body := emitArcs trim) (fee := arcTime G A U) edges num selected
    fit gap sep room (by cases trim <;> rfl)
  intro u init ready cur stop ptr len count input keep
  exact ready.arcs sub cur stop ptr len
    ((Frame.saved init 14 rfl).trans keys) ((Frame.saved init 15 rfl).trans first) count input
    (Algebraic.Record.keepSlice parent (fun x lo _ => keep x (by omega)))
    (spokes.keep (by
      intro i x lo _
      have le : z ≤ positions trim z A.card i := by
        cases trim <;> rcases i with _|(_|_) <;> simp [positions,trimAddress,gameAddress]
        omega
      exact keep x (by omega))) fit le_rfl (by omega) sep src cols room

def generateOrdinary := withIndices emitOrdinary

theorem ArcInput.generateOrdinary (h : ArcInput s pool a k p N U.card)
    (edges : IndexedWeights G ord a w s) (num : s.regs 20 = .inl U.card)
    (selected : OutputsSlice s.mem k (Network.vertices enumV U))
    (fit : N+2 < 2^w) (gap : pool+N ≤ k) (sep : k+U.card ≤ p)
    (room : p+((ordinary G U).flatMap (recordCells U)).length < 2^w) :
    let xs := (ordinary G U).flatMap (recordCells U)
    ∃ t, ExecWithin w Regional.generateOrdinary s t (G.regionSize U*22+2+U.card*16+21) ∧
      t.regs 4 = .inl (p+xs.length) ∧ t.regs 21 = .inl U.card ∧
      OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  apply h.withIndices (body := emitOrdinary) (fee := G.regionSize U*22+2) edges num selected
    fit gap sep room rfl
  intro u _ ready cur stop ptr _ _ input _
  obtain ⟨d,run,_,endAt,out,safe⟩ := ready.ordinary cur stop ptr (by omega)
    le_rfl (by omega) sep room input
  exact ⟨d,run,endAt,out,safe⟩

end GraphAlgorithms.Congestion.Network.Regional

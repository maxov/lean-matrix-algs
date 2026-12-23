import Applications.Cut.Uniform.Game.Pricing
import Applications.Cut.Uniform.Reference.Pack
import Applications.Cut.Uniform.Reference.Numerical

/-! The physical numerical board reads the same coordinates, vertex
labels, fallback, original graph and clipped weights as the machine.
All memory offsets are expressed in the dimensions of that board. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms MatrixAlgorithms Sides RAMLib RAMLib.Online.Flat
open Routing.Partitions SparseTests Cslib.GenericRAM
variable {n m k q w p : ℕ} {y : Exit 25}

structure Numerical.Board.Live (p w : ℕ) (y : Exit 25)
    (b : Numerical.Board n m (Fin q) (Fin k)) : Prop where
  tests : b.is = List.finRange q
  levels : b.ls = List.finRange k
  result : Pricing.FirstResult w (p+n+COO.width m) (Owners.input b.G b.owner) (Numerical.clipped b)
    (Registers.view (Registers.localReg 1) y.2)
  incumbent : Owners.Indicator (Owners.input b.G b.owner) b.test
    (Registers.view (Registers.localReg 1) y.2)
  ret : y.1 = y.2.regs 8
  fallback : ∀ i, y.2.mem (p+i.val) = .inr (Cut.indicator b.F.val.toFinset i)
  original : OutputsSlice y.2.mem (p+n) (Edges.graphEnc.encode ⟨n,m,b.G⟩)
  clipped : ∀ i, y.2.mem (p+n+COO.width m+i.val) = .inr (Numerical.clipped b i)

namespace Numerical.Board
variable {b : Board n m (Fin q) (Fin k)}

theorem Live.expansions_eq (h : Live p w y b) :
    Owners.expansions (Owners.input b.G b.owner) (Numerical.clipped b) = initialScore b := by
  funext i
  change (SparseTests.RAM.stream (entries (List.finRange m) b.G.src b.G.dst (List.finRange k)
    b.owner) (Numerical.clipped b)).cap (finSumFinEquiv (.inr i)) /
    Owners.balances n (Owners.sizes b.owner) i = _
  rw [← h.levels,SparseTests.RAM.cap_eq,boundary_capacity (graph b.G b.edges) b.layout,
    Owners.balances_eq b.layout,div_eq_mul_inv]
  rfl

theorem Live.first_pair (h : Live p w y b) (ne : b.is ≠ []) :
    y.1 = .inl (firstTest b ne).val ∧ y.2.regs 19 = .inr (initialScore b (firstTest b ne)) := by
  obtain ⟨pos,ret,val⟩ := h.result.selected
  rw [h.expansions_eq] at ret val
  have first : firstTest b ne = Order.firstMin (initialScore b) pos := by
    unfold firstTest
    revert ne
    rw [h.tests]
    exact fun ne => Order.firstIn_finRange _ ne pos
  rw [h.ret,first]
  exact ⟨ret,val⟩

theorem Live.first (h : Live p w y b) (ne : b.is ≠ []) :
    y.1 = .inl (firstTest b ne).val := (h.first_pair ne).1

def startState (b : Board n m (Fin q) (Fin k)) (ne : b.is ≠ []) :=
  Tape.initial (List.finRange m) b.is b.test b.K (firstTest b ne)

theorem Live.mask (h : Live p w y b) (ne : b.is ≠ []) :
    Holds (Registers.view (Registers.localReg 1) y.2) (Owners.limit n m k)
      (Cut.indicator (b.startState ne).X.val.toFinset) :=
  h.incumbent (firstTest b ne) (h.ret.symm.trans (h.first ne))

theorem Live.prices (h : Live p w y b) (ne : b.is ≠ []) :
    RAMLib.Algebraic.slice 3 vectorEnc w
      (List.ofFn (PricedState.prices b.G b.is b.ls b.owner b.t (b.startState ne)))
      (Registers.view (Registers.localReg 1) y.2) := by
  rw [← price_eq b _ h.tests h.levels]
  exact h.result.quoted

end Numerical.Board

namespace Hierarchy
variable {G : GraphAlgorithms.Graph n m} {edges : ∀ e, G.src e ≠ G.dst e} {hn : 2 ≤ n}
    {conn : Network.Connected (List.finRange m) G.src G.dst}
    {t : ℝ} {F : Side ℝ (List.finRange n)}
    {cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F}
    {ps : List (Fin n → Fin n)} {loss : ℝ} {H : Congestion.Network (Fin n) (Fin m)}

structure Saved (G : GraphAlgorithms.Graph n m) (q : ℕ) (t : ℝ) (F : Side ℝ (List.finRange n)) (mem : ℕ → ℕ ⊕ ℝ) : Prop where
  fallback : ∀ i : Fin (Fintype.card (Fin n)), mem (q+i.val) = .inr (Cut.indicator F.val.toFinset ((Fintype.equivFin (Fin n)).symm i))
  original : Cslib.GenericRAM.OutputsSlice mem (q+n) G.network.rawCells
  clipped : ∀ i : Fin (Fintype.card (Fin m)), mem (q+n+COO.width m+i.val) =
    .inr (Clipping.clip (List.finRange n) (List.finRange m) t G.weight ((Fintype.equivFin (Fin m)).symm i))

theorem live (layout : NumericalLayout G edges hn conn cert ps loss)
    (out : Packed G H w t p ps y) (saved : Saved G p t F y.2.mem) :
    NumericalLayout G edges hn conn cert ps loss (Numerical.Board.Live p w y) := by
  obtain ⟨cost,cap,solver,probe,lay,lo,good,_⟩ := layout
  refine ⟨cost,cap,solver,probe,lay,lo,good,rfl,rfl,?_,out.2.2.2.2,out.2.2.1,?_,?_,?_⟩
  · rw [show p + Fintype.card (Fin n) + COO.width (Fintype.card (Fin m)) = p+n+COO.width m by simp,
      show Numerical.clipped _ = storedClip G t from funext (Numerical.Board.physical_clip _)]
    exact out.2.2.2.1
  · intro i
    rw [saved.fallback]
    obtain ⟨v,rfl⟩ := (Fintype.equivFin (Fin n)).surjective i
    change Sum.inr (α := ℕ) (Cut.indicator F.val.toFinset _) = .inr
      (Cut.indicator (Reindex.side (Fintype.equivFin (Fin n)) F).val.toFinset _)
    simp only [Cut.indicator,List.mem_toFinset,Equiv.symm_apply_apply,Reindex.mem]
  · rw [show p + Fintype.card (Fin n) = p+n by simp]
    exact saved.original
  · intro i
    rw [Numerical.Board.physical_clip,
      show p + Fintype.card (Fin n) + COO.width (Fintype.card (Fin m)) = p+n+COO.width m by simp]
    exact saved.clipped i

end Hierarchy
end UniformCut.RAM

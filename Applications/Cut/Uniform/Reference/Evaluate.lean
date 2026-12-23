import Applications.Cut.Uniform.Reference.Update
import Algorithms.Graph.Cut.Resident

/-! Score a physical side without disturbing the persistent arrays.
Both the current and the original weights use the same endpoint table. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms SparseTests RAMLib RAMLib.Algebraic RAMLib.Registers RAMLib.Online.Flat
variable {n m k q w p v r : ℕ} {b : Board n m (Fin q) (Fin k)}
    {s t : Data 25} {T : Type} {a : PricedState.State n m (Fin q) T}
local notation "A" => rateBase n m k p
local notation "U" => p+n+COO.width m
local notation "arena" => Pricing.arena n m k (U)

theorem Position.keep (h : Position p w s b a)
    (num : t.regs 17 = s.regs 17) (coord : t.regs 18 = s.regs 18)
    (mem : ∀ j, j < arena → t.mem j = s.mem j) : Position p w t b a := by
  have gap := h.regions.1
  have small := count_le b h.tests h.levels
  unfold Pricing.arena at mem
  refine h.replace num coord (fun j hj => mem j (by omega)) ?_ ?_
  · exact fun i => (mem (Owners.limit n m k+i.val) (by omega)).trans (h.incumbent i)
  intro i
  have hi : i.val < m+q := i.isLt
  exact (mem ((U)+m+i.val) (by omega)).trans (h.weights i)

theorem Position.room (h : Position p w s b a) : (A)+m+m+n < 2^w := by
  have fit := (max_lt_iff.mp h.fit).1
  unfold Assembly.bound Assembly.front Assembly.next Assembly.buffer at fit
  omega

def evaluate (n m k p v r : ℕ) : CPU 25 :=
  rename Walk.regs (Cut.resident n m 1 (COO.columns m) v r (rateBase n m k p))

theorem Position.evaluate (h : Position p w s b a) {x : Vec m} (pos : ∀ i, 0 ≤ x i)
    {S : Sides.Side ℝ (List.finRange n)}
    (weights : Holds (view (localReg 1) s) v x)
    (mask : Holds (view (localReg 1) s) r (Cut.indicator S.val.toFinset))
    (hv : v+m ≤ A) (hr : r+n ≤ A) :
    ∃ t, Cslib.GenericRAM.ExecWithin w (Board.evaluate n m k p v r) s t (17*m+9*n+26) ∧
      t.regs 19 = .inr (Sides.value (List.finRange n) (List.finRange m) x b.G.src b.G.dst S) ∧
      t.mem = s.mem ∧ t.regs 8 = s.regs 8 ∧ t.regs 17 = s.regs 17 ∧ t.regs 18 = s.regs 18 ∧
      t.regs 24 = s.regs 24 := by
  let G : GraphAlgorithms.Graph n m := ⟨b.G.src,b.G.dst,x,pos⟩
  have room := h.room
  have big := b.hn
  have high := h.regions.2
  have head : COO.columns m+m ≤ COO.width m := by unfold COO.width COO.height COO.weights; omega
  obtain ⟨u,⟨j,hj,go⟩,val,mem⟩ := Cut.resident_spec (s := view Walk.regs s) (G := G) (c := COO.columns m)
    h.packed.table.row h.packed.table.col weights mask (valid S)
    (by omega) (by omega) hv hr (by omega : 1 < 2^w) (by omega)
  rw [← value_eq G] at val
  let t := merge Walk.regs s u
  have run : Cslib.GenericRAM.ExecWithin w (Board.evaluate n m k p v r) s t (17*m+9*n+26) :=
    ⟨j,hj,Registers.exec Walk.regs go⟩
  exact ⟨_,run,(Registers.read Walk.regs s u 19).trans val,mem,
    Frame.saved run 8 (by rfl),Frame.saved run 17 (by rfl),Frame.saved run 18 (by rfl),
    Frame.saved run 24 (by rfl)⟩

end UniformCut.RAM.Numerical.Board

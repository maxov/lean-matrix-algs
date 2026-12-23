import Applications.Cut.Uniform.Fixed.Resources

/-! Transfer standalone probability bounds to one program. A successful
first phase supplies the scale and the state relation required by the
second phase. The second phase returns an address in shared memory. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open GraphAlgorithms MatrixAlgorithms RAMLib Work
open RAMLib.Parameters (Linked Word time width)
open GraphAlgorithms.Congestion.Network
open RAMLib.Online
open Family (Dimensions)
open Online.Flat
open Cslib.GenericRAM.Algebraic
variable {r w : ℕ} {s : Online.Source}
variable {n m k : ℕ}

/-- The result is the address of the actual side mask in memory. -/
def Answer (G : GraphAlgorithms.Graph n m) (w : ℕ) (y : Exit r) :=
  ∃ (j : ℕ) (S : Finset (Fin n)), y.1 = .inl j ∧ j+n ≤ 2^w ∧
    (∀ i, y.2.mem (j+(Fintype.equivFin (Fin n) i).val) = .inr (Cut.indicator S i)) ∧
    Approximation G S

namespace Program
variable (P : Program r) (d : Dimensions) (G : GraphAlgorithms.Graph d.n d.m)

def trial (s : Online.Source) := Trial.check P.code P.out (Answer G s.width) 0

theorem solve_end {x : Data 25} {y : Data r} (fit : P.code.size < 2^s.width)
    (rel : Linked full d P.room25 x y)
    (valid : real.validMove s.width (x.regs 8) = true)
    (good : Hierarchy.Answer G s.width (x.regs 8,x)) {t : ℕ} (pos : 0 < t) :
    (P.trial d G (s := s)).risk s t (P.code.size,y) ≤ 0 := by
  have ret : y.regs P.out = x.regs 8 := by rw [← rel.data]; rfl
  have ans : Answer G s.width (y.regs P.out,y) := by
    rw [ret]
    rw [← rel.data] at good ⊢
    exact good
  rw [Trial.halt _ (P.code.halt P.out fit (ret.symm ▸ valid)) pos]
  simp [trial,Trial.check,ans]

local notation "target" => P.trial d G (s := s)
local notation "num" => after d.n d.m d.b

theorem solve_compare (fit : P.code.size < 2^s.width)
    (room : Space d s.width)
    (sim : Sim s (Linked full d P.room25) (num) P.solve (time d.n k) (time d.n k))
    {x : Data 25} {y : Data r} (rel : Linked full d P.room25 x y)
    {t : ℕ} (le : budget k d.n d.m ≤ t) :
    (target).risk s t (7+P.signs.size+1,y) ≤
      (Trial.check (num) 8 (Hierarchy.Answer G s.width) 0).risk s (Family.clock d.n d.m) (0,x) := by
  let old := Trial.check (num) 8 (Hierarchy.Answer G s.width) 0
  have src : Placed s old.code 0 (num) := Placed.top _ _ room.last
  have dst : Placed s (target).code (7+P.signs.size+1) P.solve :=
    (Placed.top P.code P.out fit).right.right.right
  apply sim src dst (H := Family.clock d.n d.m) (B := 0) Parameters.one_le_time le_rfl
    _ x y rel _ le_rfl t (by simpa only [zero_add,budget] using le)
  intro u v pair j _ l enough
  rw [zero_add,show 7+P.signs.size+1+P.solve.size = P.code.size by
    change _ = 7+(P.signs.size+(1+P.solve.size)); omega]
  apply Trial.continue_check room.last
  intro pos valid ans
  exact P.solve_end d G fit pair valid ans
    ((Nat.mul_pos (Parameters.one_le_time (n := d.n) (k := k)) pos).trans_le enough)

theorem link (fit : P.code.size < 2^s.width) (room : Space d s.width)
    (compiled : P.Compiled k) (wide : width d.n k ≤ s.width)
    {Good : Exit 25 → Prop} {δ ε : ℝ}
    (first : (Trial.check (before d.n) 24 Good δ).risk s (Family.clock d.n d.m)
      (0,start25 G.network.rawCells) ≤ ε)
    (second : ∀ x : Data 25, Good (x.regs 24,x) → x.regs 24 = .inl d.b ∧
      (Trial.check (num) 8 (Hierarchy.Answer G s.width) 0).risk s (Family.clock d.n d.m) (0,x) ≤ δ) :
    (target).risk s (clock k d.n d.m) (0,start r G.network.rawCells) ≤ ε := by
  obtain ⟨sim,solve⟩ := compiled d s wide
  have place := Placed.top (s := s) P.code P.out fit
  have bound := room.saved
  unfold savedEnd at bound
  obtain ⟨y,run,rel⟩ := P.read_spec d G (by omega : COO.width d.m+d.n < 2^s.width)
  let old := Trial.check (before d.n) 24 Good δ
  have src : Placed s old.code 0 (before d.n) := Placed.top _ _ room.first
  have dst : Placed s (target).code 7 P.signs := place.right.left
  let B := 1+budget k d.n d.m
  have stop : Compare s (Linked front d P.room25) old (target) (Family.clock d.n d.m)
      (time d.n k) B (0+(before d.n).size) (7+P.signs.size) := by
    intro x u pair j _ l enough
    rw [zero_add]
    apply Trial.continue_check room.first
    intro _ _ good
    obtain ⟨key,h⟩ := second x good
    have hi := room.scale
    have small := d.scale
    obtain ⟨v,move,out⟩ := P.capture_spec d pair key (by omega : d.b < 2^s.width)
    have save : Placed s (target).code (7+P.signs.size) (.cpu P.capture) := place.right.right.left
    unfold B at enough
    rw [Trial.path _ (save.cpu move) (by omega)]
    exact (P.solve_compare d G fit room solve out (by omega)).trans h
  have init : Placed s (target).code 0 (.cpu P.read) := place.left
  rw [Trial.path _ (init.cpu run) (by unfold clock; omega)]
  apply le_trans _ first
  exact sim src dst Parameters.one_le_time le_rfl stop _ _ rel _ le_rfl _
    (by unfold clock B budget; omega)

end Program
end UniformCut.RAM.Fixed

import Applications.Cut.Uniform.Reference.Position
import Applications.Cut.Uniform.Reference.SweepChoice
import Algorithms.Graph.Sweep.Resident

/-! After a hit, reuse the private solver workspace to run the sweep
and overwrite the old incumbent. Neither the weights nor the label
count change on this branch. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms RealCut SparseTests
open RAMLib RAMLib.Registers RAMLib.Online.Flat
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b} {u : Turn n m}
local notation "R" => Owners.limit n m k
local notation "D" => diagonalAt n m k p
local notation "H" => walkSolver n m k p
local notation "A" => rateBase n m k p
local notation "U" => p+n+COO.width m

def threshold (n : ℕ) : ℚ := ((Nat.sqrt (1444*Work.bits n):ℚ)+1)/16

theorem threshold_eq (n : ℕ) : (threshold n : ℝ) = factor (List.finRange n) := by
  simp [threshold,factor,sweepScale,Work.bits]

theorem sweep_room (hn : 2 ≤ n) (density : m ≤ n^2) : Sweep.Space (ticketWidth n) n m := by
  have lo := Work.bits_two hn
  have hi := Work.sweep_room density
  have big : 2^(Work.depth n+3) ≤ 2^ticketWidth n :=
    Nat.pow_le_pow_right (by decide) (by unfold ticketWidth Work.depth; omega)
  rw [pow_add] at big
  constructor
  · unfold ticketWidth
    omega
  unfold Sweep.vertices Sweep.out Sweep.scores
  omega

def sweep (n m k p : ℕ) : CPU 25 :=
  rename Walk.regs (Sweep.resident n m 1 (COO.columns m) (rateBase n m k p)
    (diagonalAt n m k p+n) (walkSolver n m k p) (Owners.limit n m k) (threshold n))

theorem Powered.sweep (h : Powered p w y b σ u) (hit : y.2.regs 24 = .inl 0) :
    ∃ t, Cslib.GenericRAM.ExecWithin w (Board.sweep n m k p) y.2 t (Sweep.residentTime n m) ∧
      Position p w t b (b.after σ u) ∧ t.regs 8 = y.2.regs 8 := by
  let G := b.sweepGraph (σ.val)
  have old := h.held
  obtain ⟨gap,base⟩ := old.regions
  have density : m ≤ n^2 := by simpa using b.cert.length_bound
  obtain ⟨wt,_,x,vec,eq⟩ := h.choice hit
  have room := solver_room h.fit
  have low : (A)+m ≤ H := by
    have safe := pool_safe n m k p
    unfold poolAt walkAt Assembly.buffer at safe
    unfold walkSolver
    omega
  have src : COO.columns m+m ≤ A := by
    unfold COO.width COO.height COO.weights COO.columns at *
    omega
  have hn := b.hn
  obtain ⟨d,⟨j,hj,go⟩,⟨π,l,sorted,first,out⟩,fr,keep⟩ := Sweep.resident_spec
    (G := G) (s := view Walk.regs y.2) (h := (H)) (d := (R)) (p := (D)+n)
    (a := (A)) (r := 1) (c := COO.columns m) (by omega) (sweep_room hn density)
    (by omega : (H)+24+2^ticketWidth n < 2^w)
    (by unfold COO.columns at src; omega) (by omega) low (by unfold walkSolver; omega)
    (by omega) h.held.packed.table.row h.held.packed.table.col h.arrays.scaled vec (threshold n)
  rw [threshold_eq] at first
  have mask : (b.after σ u).X.val.toFinset = GraphAlgorithms.Sweep.side π l :=
    eq.symm.trans (FirstOrder.selected (Work.sweep_room density) (by omega) sorted first)
  let t := merge Walk.regs y.2 d
  have saved (i) (hi : RateLoop.persistent i) : t.regs i = y.2.regs i := by
    have reg : ∀ j, RateLoop.persistent (Walk.regs j) → 15 ≤ j.val := by
      unfold RateLoop.persistent
      decide
    by_cases e : ∃ j, Walk.regs j = i
    · obtain ⟨j,rfl⟩ := e
      exact (Registers.read Walk.regs y.2 d j).trans (keep j (reg j hi))
    exact Registers.other Walk.regs y.2 d i (by simpa using e)
  refine ⟨t,⟨j,hj,Registers.exec Walk.regs go⟩,old.replace
    (saved 17 (by simp [RateLoop.persistent])) (saved 18 (by simp [RateLoop.persistent])) ?_ ?_ ?_,
    saved 8 (by simp [RateLoop.persistent])⟩
  · intro j hj
    exact fr j (by omega) (by omega)
  · rw [mask]
    exact out
  have val : vector (b.after σ u) = vector (σ.val) := by
    unfold vector
    rw [wt]
  rw [val]
  intro i
  have hi : i.val < m+q := i.isLt
  exact (fr ((U)+m+i.val) (by omega) (by omega)).trans (old.weights i)

end UniformCut.RAM.Numerical.Board

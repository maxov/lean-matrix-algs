import Algorithms.Cut.Uniform.Trials.Theory.ProbeLaw
import Algorithms.Machine.Randomness.Sampling.Words.Layout

/-! Generate the random words for one probe batch. The first row is
Gaussian and the following rows are Cauchy. The time here ends at the
word generator's halt and excludes the arithmetic decoder. -/
noncomputable section
namespace UniformCut.Grid.Coordinates
open RAMLib Cslib Work RAMLib.Approximation
variable {n m r p w : ℕ}

def count (n r : ℕ) := n+72*r*n
def time (n r : ℕ) := Words.time .bit (count n r) (width r)

def layout (n r : ℕ) : Words.Layout (count n r) (width r) (Batch n r (Word r)) :=
  Words.Layout.append (Equiv.refl _) (Words.Layout.rows (72*r) (Equiv.refl _))

theorem layout_entry (x : Words.Buffer (count n r) (width r)) (j : Fin (72*r)) (i : Fin n) :
    (layout n r x).1 i = x (Fin.castAdd (72*r*n) i) ∧
    (layout n r x).2 j i = x (Fin.natAdd n (finProdFinEquiv (j,i))) :=
  ⟨rfl,rfl⟩

theorem source_cost (hn : 0 < n) (hr : 0 < r) :
    time n r ≤ 30000*n*r^2 := by
  have count_le : count n r ≤ 73*n*r := by
    have le := Nat.le_mul_of_pos_right n hr
    unfold count
    rw [show 72*r*n = 72*(n*r) by ring,mul_assoc]
    omega
  have bill := Nat.mul_le_mul (show 6*width r+4+5 ≤ 393*r by unfold width; omega) count_le
  rw [show 393*r*(73*n*r) = 28689*(n*r^2) by ring] at bill
  have : 0 < n*r^2 := by positivity
  change (6*width r+4+5)*count n r+3 ≤ _
  rw [mul_assoc 30000]
  omega

theorem source_fits (room : bits n ≤ r) (wide : 65*r ≤ w) :
    WordRAM.Fits w (0+count n r) ∧ WordRAM.Fits w (2^width r) := by
  have hr := (bits_pos n).trans_le room
  have a : n < 2^r := (Work.width n).trans_le (Nat.pow_le_pow_right (by decide) room)
  have b : 1+72*r ≤ 2^(7+r) := by
    have := Nat.lt_two_pow_self (n := r)
    rw [pow_add]
    omega
  constructor
  · rw [WordRAM.Fits,zero_add,count,show n+72*r*n = (1+72*r)*n by ring]
    refine (Nat.mul_le_mul b a.le).trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)

def read (m r : ℕ) (t : Batch n r (Word r)) :=
  decode (r := r) m (sample m r (Gaussian.cdf (width r)) (cauchy (width r)) t)

theorem source_law (m : ℕ) (fit : WordRAM.Fits w (p+count n r))
    (wide : WordRAM.Fits w (2^width r)) :
    let z := Words.run .bit w p (count n r) (width r)
    z.IsQueryBounded (width r*count n r) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    (∀ cfg ∈ z.support, ∃ t, cfg = .halted 0 t ∧
      Words.Written p (count n r) (width r) (Words.start p (count n r) (width r)) t) ∧
    ∀ f, z.expectReal (fun cfg =>
      f (read m r (layout n r (Words.observe p (count n r) (width r) cfg)))) =
        (probes n m r).mean f := by
  obtain ⟨calls,allowed,out,_⟩ := Words.supply .bit fit wide
  exact ⟨calls,allowed,out,fun f =>
    Words.Layout.law (layout n r) .bit fit wide (fun a => f (read m r a))⟩

end UniformCut.Grid.Coordinates

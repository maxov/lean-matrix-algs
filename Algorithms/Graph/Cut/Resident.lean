import Algorithms.Graph.Incidence.Rayleigh
import Algorithms.Graph.Cut.Theory

/-! Evaluate the expansion of a resident cut mask. The membership and
weight arrays can occur in either order, and all memory is preserved. -/
noncomputable section
namespace GraphAlgorithms.Cut
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w r c p v q : ℕ} {G : Graph n m} {S : Finset (Fin n)} {s : D}

theorem dot_indicator (S : Finset (Fin n)) :
    dotProduct (indicator S) (indicator S) = (S.card : ℝ) := by
  rw [← sum_indicator,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp [indicator]

def resident (n m r c v q p : ℕ) : Block :=
  .seq (Edges.rayleighAt n m r c v q p) <| .seq (.op (.const 2 (.word n))) <|
  .seq (.op (.alu .toField 9 ![2])) <| .seq (.op (.alu .sub 9 ![9,11])) <|
  .seq (takeMin 11 9) (.op (.alu .div 19 ![7,11]))

theorem resident_spec (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (data : Holds s v G.weight) (vec : Holds s q (indicator S)) (valid : Valid S)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (hq : q+n ≤ p)
    (one : 1 < 2^w) (room : p < 2^w) :
    ∃ t, ExecWithin w (resident n m r c v q p) s t (17*m+9*n+26) ∧
      t.regs 19 = .inr (expansion G S) ∧ t.mem = s.mem := by
  obtain ⟨u,run,en,norm,_,mem⟩ := Edges.rayleighAt_spec (G := G) rows cols data vec hr hc hv one hq room
  rw [energy_eq_capacity] at en
  rw [dot_indicator] at norm
  have fit : n < 2^w := by omega
  let a := u.set 2 (.inl n)
  let b := a.set 9 (.inr n)
  let d := b.set 9 (.inr ((n : ℝ) - S.card))
  have size := exec_word (s := u) (dst := 2) fit
  have cast := exec_toField (s := a) (a := 2) (dst := 9) rfl fit
  have diff := exec_sub (s := b) (w := w) (dst := 9) (a := 9) (b := 11)
    (x := (n : ℝ)) (y := (S.card : ℝ)) rfl norm
  obtain ⟨e,branch,bal,keep⟩ := takeMin_spec (s := d) (a := 11) (b := 9) (x := (S.card : ℝ))
    (y := (n : ℝ) - S.card) w norm rfl
  have hb : e.regs 11 = .inr (balance S) := by
    rw [balance, Nat.cast_min, Nat.cast_sub (show S.card ≤ n by simpa using S.card_le_univ)]
    exact bal
  have hc : e.regs 7 = .inr (capacity G S) := (keep.reg 7 (by decide)).trans en
  have positive : 0 < (balance S : ℝ) := Nat.cast_pos.mpr ((balance_pos _).mpr valid)
  have divide := exec_div (w := w) (dst := 19) hc hb positive.ne'
  exact ⟨_,run.seq (size.seq (cast.seq (diff.seq (branch.seq divide)))).within,rfl,keep.mem_eq.trans mem⟩

end GraphAlgorithms.Cut

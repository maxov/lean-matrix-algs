import Applications.Discrepancy.Gaussian.Dyadic.Propose

/-! A direct refinement of the recursive bisection. The smaller
interval is represented by the two live rational registers. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

def loop : Prog := .loop (.test .lt ![44,42]) propose

def loopTime (n k : ℕ) := k*(proposalTime n+2)+2

theorem loop_spec (h : Ready s w p q A H j k) :
    ∃ t, ExecWithin w loop s t (loopTime n k) ∧
      t.regs 43 = .inr (point H (bisect (scaleTest A) H k j)) := by
  induction k generalizing j s with
  | zero =>
    have go : Exec w loop s s 2 :=
      .loop_exit ((lt_eval w h.unitLen h.width).trans (by simp))
    rw [show loopTime n 0 = 2 by simp [loopTime],bisect]
    exact ⟨_,go.within,h.low⟩
  | succ k ih =>
    have test := lt_eval w h.unitLen h.width
    rw [decide_eq_true (gap_lt H k)] at test
    obtain ⟨a,step,g⟩ := propose_spec h
    obtain ⟨t,run,out⟩ := ih g
    rw [bisect,show loopTime n (k+1) = proposalTime n+loopTime n k+2 by unfold loopTime; ring]
    exact ⟨_,.loop_iter test step run,out⟩

def run : Prog := .seq build <| .seq radius <| .seq setup loop

def budget (n H : ℕ) := (Interpolation.budget n+3)+(rangeCost H+(7+loopTime n (calls H)))

theorem run_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    ∃ t, ExecWithin w run s t (budget n (searchHeight A)) ∧ t.regs 43 = .inr (search A) := by
  obtain ⟨a,p,q,make,h⟩ := build_spec (A := A) zero cells hw
  obtain ⟨b,get,val,g⟩ := radius_spec h
  obtain ⟨u,set,start⟩ := setup_spec g val
  obtain ⟨t,go,out⟩ := loop_spec start
  exact ⟨_,make.seq (get.seq (set.within.seq go)),out⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic

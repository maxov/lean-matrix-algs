import Applications.Discrepancy.Gaussian.Dyadic.Bracket

/-! Halve the width before querying the midpoint. A failed test
moves the lower endpoint, a successful one leaves it in place. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

def choose : Prog := .branch (belowLength 40 35) (.op (.copy 43 41)) .skip

theorem choose_spec {b : Bool} (h : Ready s w p q A H j k)
    (val : s.regs 41 = .inr (point H i)) (bit : s.regs 40 = .inl b.toNat) :
    ∃ t, Exec w choose s t 2 ∧ Ready t w p q A H (if b then j else i) k := by
  have fit := (Nat.le_add_left 1 n).trans_lt h.data.fit
  have test := belowLength_eval fit (Bool.toNat_le b) bit h.data.one
  cases b with
  | true => exact ⟨_,.branch_neg (n := 0) (test.trans (by decide)) .skip,h⟩
  | false =>
    have go : Exec w choose s (s.set 43 (.inr (point H i))) 2 :=
      .branch_pos (n := 1) (test.trans (by decide)) (move val)
    exact ⟨_,go,h.data.keep (Frame.set ..) (by decide),h.width,rfl,h.unitLen,h.two⟩

def propose : Prog :=
  .seq (.op (.alu .div 42 ![42,45])) <| .seq (.op (.alu .add 41 ![43,42])) (.seq query choose)

def proposalTime (n : ℕ) := 1+(1+((1+cost (n+1))+2))

theorem propose_spec (h : Ready s w p q A H j (k+1)) :
    ∃ t, ExecWithin w propose s t (proposalTime n) ∧
      Ready t w p q A H (if scaleTest A (point H (j+2^k)) then j else j+2^k) k := by
  have half := exec_div (w := w) (dst := 42) h.width h.two two_ne_zero
  rw [gap_half] at half
  let a := s.set 42 (.inr (gap H k))
  have mid := exec_add (s := a) (w := w) (dst := 41) (a := 43) (b := 42)
    (x := point H j) (y := gap H k) h.low rfl
  rw [gap_step] at mid
  have g : Cache (a.set 41 (.inr (point H (j+2^k)))) w p q A :=
    (h.data.keep (Frame.set (s := s) (i := 42) (v := .inr (gap H k))) (by decide)).keep
      (Frame.set ..) (by decide)
  obtain ⟨u,run,bit,f⟩ := query_spec (A := A) (x := point H (j+2^k)) g rfl
  have r : Ready u w p q A H j k :=
    ⟨g.keep f (by decide),f.reg _ (by decide), (f.reg _ (by decide)).trans h.low,
      (f.reg _ (by decide)).trans h.unitLen,(f.reg _ (by decide)).trans h.two⟩
  obtain ⟨t,go,z⟩ := choose_spec (i := j+2^k) (b := scaleTest A (point H (j+2^k))) r
    (f.reg _ (by decide)) bit
  exact ⟨_,half.within.seq (mid.within.seq (run.seq go.within)),z⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic

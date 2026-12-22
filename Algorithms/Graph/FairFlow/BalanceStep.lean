import Algorithms.Graph.FairFlow.BalanceValue
import Algorithms.Machine.Algebraic.WordIndex
import Algorithms.Machine.Algebraic.Equality

/-! Read a row of four unprefixed columns. Compute its leaf address
from the original index so that zero rows can be skipped. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w n p q a i k z r : ℕ} {s : D} {d x y u : ℝ}

def balanceRow : Block :=
  .seq (loadAt 12 16 7 3) <| .seq (loadAt 13 16 6 3) <|
  .seq (loadAt 14 16 22 3) <| .seq (loadAt 15 16 5 3) <|
  .seq (wordAddress 17 9 10 3) (.op (.alu .wordAdd 3 ![3,1]))

def balanceStep (supply : Bool) : Block := .seq balanceRow (balanceCalc supply)

theorem balanceStep_spec (supply : Bool) (cur : s.regs 3 = .inl i) (one : s.regs 1 = .inl 1)
    (unit : s.regs 8 = .inr 1) (first : s.regs 9 = .inl a) (stride : s.regs 10 = .inl 2)
    (mass : s.regs 7 = .inl p) (cut : s.regs 6 = .inl q) (side : s.regs 22 = .inl r)
    (active : s.regs 5 = .inl z) (md : s.mem (p+i) = .inr d) (mx : s.mem (q+i) = .inr x)
    (my : s.mem (r+i) = .inr y) (mu : s.mem (z+i) = .inr u)
    (fd : p+i < 2^w) (fx : q+i < 2^w) (fy : r+i < 2^w) (fu : z+i < 2^w)
    (small : i+1 < 2^w) (two : 2 < 2^w) (fit : a+2*i < 2^w) :
    ∃ t, ExecWithin w (balanceStep supply) s t 18 ∧ t.regs 3 = .inl (i+1) ∧
      t.mem = s.mem ∧ t.regs 17 = .inl (a+2*i) ∧
      t.regs 12 = .inr (balanceValue supply d x y u) := by
  let v := ((((((((((s.set 16 (.inl (p+i))).set 12 (.inr d)).set 16 (.inl (q+i))).set 13
    (.inr x)).set 16 (.inl (r+i))).set 14 (.inr y)).set 16 (.inl (z+i))).set 15
    (.inr u)).set 17 (.inl (a+2*i))).set 3 (.inl (i+1)))
  have read : Exec w balanceRow s v 11 := by
    unfold balanceRow
    exact thenDo 9 (exec_loadFieldAt mass cur fd md) <|
      thenDo 7 (exec_loadFieldAt (a := q) (i := i) cut cur fx mx) <|
      thenDo 5 (exec_loadFieldAt (a := r) (i := i) side cur fy my) <|
      thenDo 3 (exec_loadFieldAt (a := z) (i := i) active cur fu mu) <|
      thenDo 1 (exec_wordAddress (p := a) (d := 2) (i := i) first stride cur
        (by decide) two (by omega) fit)
        (exec_wordAdd (u := i) (v := 1) cur one small)
  obtain ⟨t,go,val,mem⟩ := balanceCalc_spec (s := v) (w := w) (d := d) (x := x)
    (y := y) (u := u) supply unit rfl rfl rfl rfl
  exact ⟨t,read.within.seq go,(Frame.saved go 3 (by cases supply <;> rfl)).trans (by rfl),
    mem,(Frame.saved go 17 (by cases supply <;> rfl)).trans (by rfl),val⟩

end GraphAlgorithms.Congestion.Network.Regional

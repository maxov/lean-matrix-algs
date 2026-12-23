import Algorithms.Cut.Uniform.Complexity.Theory.ScheduleCost
import Algorithms.Machine.Algebraic.Literal
import Algorithms.Machine.IntegerSearch.FieldBits
import Algorithms.Machine.IntegerSearch.Rounded
import Algorithms.Machine.RAM.Prefix

/-! Compute the two game scales from the vertex count in register zero.
The binary width and rounded integer root use fixed code. -/
noncomputable section
namespace UniformCut.RAM.Scales
open RealCut Work Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {w n b : ℕ} {s : Data real 9}

def low := Registers.initial (show 4 ≤ 9 by decide)
def slots := Registers.initial (show 7 ≤ 9 by decide)
def prepare : Code real 9 :=
  .seq (.op (.alu .toField 7 ![3])) <|
  .seq (.op (.const 8 (.rational (7/10)))) <|
  .seq (.op (.alu .mul 8 ![8,7])) <|
  .seq (.op (.const 0 (.rational 1444))) (.op (.alu .mul 0 ![0,7]))

def finish : Code real 9 :=
  .seq (.op (.const 1 (.rational 1))) <| .seq (.op (.alu .add 3 ![3,1])) <|
  .seq (.op (.const 2 (.rational (1/16)))) (.op (.alu .mul 3 ![3,2]))

def program : Code real 9 :=
  .seq (.op (.alu .toField 0 ![0])) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (fieldBits low) <| .seq prepare <| .seq (IntegerSearch.sqrt slots) finish

theorem prepare_spec (width : s.regs 3 = .inl b) (fit : b < 2^w) :
    ∃ t, Exec w prepare s t 5 ∧ t.regs 0 = .inr (↑(1444*b:ℕ):ℝ) ∧
      t.regs 8 = .inr (entropyScale b) := by
  refine ⟨_,thenDo 4 (exec_toField width fit) <|
    thenDo 3 (exec_rational w (7/10)) <|
    thenDo 2 (exec_mul (x := ((7/10:ℚ):ℝ)) (y := (b:ℝ)) rfl rfl) <|
    thenDo 1 (exec_rational w 1444) (exec_mul (x := ((1444:ℚ):ℝ)) (y := (b:ℝ)) rfl rfl),
    ?_,?_⟩
  · norm_num [Data.set]
  norm_num [Data.set,entropyScale]
  ring_nf

theorem finish_spec (w : ℕ) (v : s.regs 3 = .inr (Nat.sqrt (1444*b):ℝ))
    (a : s.regs 8 = .inr (entropyScale b)) :
    ∃ t, Exec w finish s t 4 ∧ t.regs 3 = .inr (sweepScale b) ∧
      t.regs 8 = .inr (entropyScale b) := by
  let y : ℝ := Nat.sqrt (1444*b)
  refine ⟨_,thenDo 3 exec_one <|
    thenDo 2 (exec_add (x := y) (y := 1) (by exact v) rfl) <|
    thenDo 1 (exec_rational w (1/16)) (exec_mul (x := y+1) (y := ((1/16:ℚ):ℝ)) rfl rfl),
    ?_,a⟩
  norm_num [Data.set,sweepScale,y]
  ring_nf

theorem spec (hn : 2 ≤ n) (input : s.regs 0 = .inl n) (fit : n < 2^w) :
    ∃ t, ExecWithin w program s t (200 + 15*bits n) ∧
      t.regs 3 = .inr (factor (List.finRange n)) ∧
      t.regs 8 = .inr (ell (List.finRange n)) ∧ t.mem = s.mem := by
  let u := (s.set 0 (.inr (n:ℝ))).set 1 (.inl 1)
  have small : bits n < 2^w := by
    have := (Nat.lt_two_pow_self (n := n.log2)).trans_le (Nat.log2_self_le (by omega : n ≠ 0))
    unfold bits
    omega
  have size : ⌈(n:ℝ)⌉₊.log2 + 1 < 2^w := by simpa [bits] using small
  obtain ⟨a,first,c,_,_⟩ := fieldBits_spec (s := u) (u := low) (x := (n:ℝ)) rfl rfl
    (by positivity) size
  rw [Nat.ceil_natCast] at first c
  obtain ⟨d,h,p,q⟩ := prepare_spec (s := a) c small
  obtain ⟨t,r,y⟩ := IntegerSearch.sqrt_spec (u := slots) (s := d) (n := 1444*bits n) w p
  obtain ⟨v,f,i,j⟩ := finish_spec (s := t) (b := bits n) w y
    ((Frame.saved r.within 8 (by decide)).trans q)
  have ex : Exec w program s v
      (1+(1+(4*bits n+9+(5+(IntegerSearch.sqrtCost (1444*bits n)+4))))) :=
    (exec_toField input fit).seq ((exec_word (show 1 < 2^w by omega)).seq
      (first.seq (h.seq (r.seq f))))
  have lim : Nat.clog 2 (Nat.sqrt (1444*bits n)+1) ≤ 11+bits n := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := Nat.sqrt_le_self (1444*bits n)
    have := Nat.lt_two_pow_self (n := bits n)
    omega
  rw [factor,ell,List.length_finRange]
  exact ⟨_,⟨_,by unfold IntegerSearch.sqrtCost; omega,ex⟩,i,j,
    (Frame.scratch ex.within Set.univ (by decide)).mem_eq⟩

end UniformCut.RAM.Scales

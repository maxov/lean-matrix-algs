import NonuniformCut.RadiusEmit

/-! A callable scale enumerator. The output buffer needs at most one
cell per input distance. A zero minimum ends the traversal. -/
namespace SC.Radii
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q ArrayAt Block)
open MatrixAlgorithms.Dense

variable {n i j p w r : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {lo z q : ℚ}

theorem literal {dst : Fin 28} (w : ℕ) (q : ℚ) :
    Exec (M := Q) w (.op (.const dst (.rational q))) s (s.set dst (.inr q)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.const (M := Q) dst (.rational q)).eval w s = _
  simp [Op.eval,constant,Data.put,admissible,q.den_ne_zero,Rat.num_div_den]

def prepare : Block :=
  .seq (.op (.const 6 (.rational 0))) <| .seq (.op (.const 7 (.rational 8))) <|
  .seq (.op (.const 8 (.rational 4096))) <| .seq (.op (.const 9 (.rational 0)))
    (.op (.const 12 (.word 0)))

def enumerate : Block := .seq prepare (.seq search loop)
def cost (n m : ℕ) := 5+(searchCost n+(m*rate n+2))

theorem enumerate_spec (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl (n*n))
    (src : s.regs 4 = .inl p) (dst : s.regs 5 = .inl r)
    (data : ArrayAt s w p (flat (Matrix.of d))) (sep : p+n*n ≤ r)
    (fit : r+(rationalScales d).card < 2^w) :
    ∃ a, ExecWithin w enumerate s a (cost n (rationalScales d).card) ∧
      Progress s a w p r d (rationalScales d).card := by
  have start : ∃ b, Exec w prepare s b 5 ∧ DataAt b w p d ∧
      b.regs 7 = .inr 8 ∧ b.regs 9 = .inr 0 ∧ b.regs 12 = .inl 0 ∧
      b.regs 5 = .inl r ∧ b.mem = s.mem := by
    exact ⟨_,thenDo 4 exec_zero <| thenDo 3 (literal w 8) <| thenDo 2 (literal w 4096) <|
      thenDo 1 exec_zero (exec_word (Nat.two_pow_pos w)),⟨one,len,src,rfl,rfl,data.keep rfl⟩,
      rfl,rfl,rfl,dst,rfl⟩
  obtain ⟨b,setup,h,eight,lo,c,ptr,mem⟩ := start
  obtain ⟨u,run,z,f⟩ := search_spec h lo
  have init : Progress s u w p r d 0 :=
    ⟨h.keep f,(f.reg 5 (by decide)).trans ptr,(f.reg 7 (by decide)).trans eight,
      (f.reg 12 (by decide)).trans c,Nat.zero_le _,fun _ hx => False.elim (by omega),
      fun _ _ => congrFun (f.mem_eq.trans mem) _,0,Or.inl ⟨rfl,rfl⟩,z⟩
  obtain ⟨a,tail,out⟩ := loop_spec init sep fit
  rw [Nat.sub_zero] at tail
  exact ⟨_,setup.within.seq (run.seq tail),out⟩

theorem card_le (d : Fin n → Fin n → ℚ) : (rationalScales d).card ≤ n*n := by
  simpa using rationalScales_card d

end SC.Radii

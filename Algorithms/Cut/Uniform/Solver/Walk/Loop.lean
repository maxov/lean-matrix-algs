import Algorithms.Cut.Uniform.Solver.Walk.Test
import Algorithms.Machine.Algebraic.FirstHit

/-! In-place power iteration. All steps use the same resident ticket table.
A successful exit leaves the first passing vector in the current buffer. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms Kernel GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Electrical.Power
open RAMLib RAMLib.Algebraic RAMLib.Registers RAMLib.Online.Flat Cslib.GenericRAM
open Cslib.GenericRAM.Algebraic
variable {n m k p w v q r c a d : ℕ} {G : GraphAlgorithms.Graph n m} {x : Vec n}
    {s : RAMLib.Online.Flat.Data 25} {words : Pool n m k}

def powerLoop (r c a q d n m k p : ℕ) : CPU 25 :=
  .seq (.seq (.op (.const 23 (.word 0))) (.op (.const 24 (.word (6*p)))))
    (.loop (belowLength 23 24) (.seq (advance r c a q d n m k p) (test r c a d n m)))

def loopTime (n m k p : ℕ) := 2+(6*p*(stepTime n m k p+(17*m+9*n+26)+2)+2)

def Result (p d : ℕ) (passes : Vec n → Prop) (y : ℕ → Vec n) (t : RAMLib.Online.Flat.Data 25) :=
  (t.regs 24 = .inl (6*p) ∧ ∀ i < 6*p, ¬passes (y (i+1))) ∨
  (t.regs 24 = .inl 0 ∧ ∃ i, i < 6*p ∧ passes (y (i+1)) ∧
    (∀ j < i, ¬passes (y (j+1))) ∧ Holds (view regs t) (d+n) (y (i+1)))

theorem powerLoop_spec (h : Fixed G words r c a q d p w v s) (fit : 6*p < 2^v)
    (input : Holds (view regs s) (d+n) (WalkCall.center x))
    (norm : let y := WalkCall.power (Numerical.resolve G p w (tickets G words)) x
      ∀ i, (∀ j < i, ¬Good G (y (j+1))) →
        Spectral.dot (List.finRange n) (y i) (y i) ≤ ((2:ℝ)^(p*13))^2) :
    ∃ t, ExecWithin v (powerLoop r c a q d n m k p) s t (loopTime n m k p) ∧
      Result p d (Good G) (WalkCall.power (Numerical.resolve G p w (tickets G words)) x) t ∧
      (∀ j, j < d+n ∨ d+n+n+25+2^w ≤ j → t.mem j = s.mem j) ∧
      ∀ j, RateLoop.persistent j → t.regs j = s.regs j := by
  let y := WalkCall.power (Numerical.resolve G p w (tickets G words)) x
  let I (i : ℕ) (z : RAMLib.Online.Flat.Data 25) :=
    Holds (view regs z) (d+n) (y i) ∧
    (∀ j, j < d+n ∨ d+n+n+25+2^w ≤ j → z.mem j = s.mem j) ∧
    ∀ j, RateLoop.persistent j → z.regs j = s.regs j
  let u := (s.set 23 (.inl 0)).set 24 (.inl (6*p))
  have init : I 0 u := ⟨input,fun _ _ => rfl,by
    rintro _ (rfl|rfl|rfl|rfl|rfl) <;> rfl⟩
  obtain ⟨t,run,exit⟩ := scanUntil (body := .seq (advance r c a q d n m k p) (test r c a d n m))
    (cost := stepTime n m k p+(17*m+9*n+26)) 23 24 fit (fun i => Good G (y (i+1)))
    I init rfl rfl (by
      rintro i z lt past ⟨inp,fr,kept⟩ idx lim
      have old := h.keep (t := z) (fun j hj => fr j (.inl hj))
      obtain ⟨b,go,vec,same,save⟩ := advance_spec old inp (norm i past)
      obtain ⟨e,last,next,ok,mem,fix⟩ := test_spec
        (old.keep (t := b) (fun j hj => same j (.inl hj))) vec
        ((save 23 (.inr (.inl rfl))).trans idx) ((save 24 (.inr (.inr rfl))).trans lim)
        (lt_of_le_of_lt lt fit)
      refine ⟨e,go.seq last,⟨?_,?_,?_⟩,next,ok⟩
      · exact fun j => (congrFun mem _).trans (vec j)
      · exact fun j hj => (congrFun mem _).trans ((same j hj).trans (fr j hj))
      exact fun j hj => (fix j hj).trans ((save j (.inl hj)).trans (kept j hj)))
  refine ⟨t,((exec_word (Nat.two_pow_pos v)).seq (exec_word fit)).within.seq run,?_⟩
  rcases exit with ⟨data,lim,no⟩|⟨i,lt,yes,prev,data,lim⟩
  · exact ⟨.inl ⟨lim,no⟩,data.2⟩
  exact ⟨.inr ⟨lim,i,lt,yes,prev,data.1⟩,data.2⟩

end UniformCut.RAM.Walk

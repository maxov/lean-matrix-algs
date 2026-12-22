module
public import Algorithms.Machine.Memory.Scratch
public import Algorithms.Foundations.Probability.Crossing
public import Algorithms.Machine.Randomness.Sampling.Sampler
public import Algorithms.Machine.Algebraic.Order

/-! Two passes, first for total mass, then to the first crossing.
The loop retains the previous index and its left endpoint. -/
@[expose] public section
namespace RAMLib.Weighted
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic RAMLib.Random
open Sampler (D Block)
noncomputable section
variable {w d i R : ℕ} {s t : D} {v : Fin d → ℝ} {z : Fin R}

structure Scan (v : Fin d → ℝ) (i : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl d
  idx : s.regs 3 = .inl i
  base : s.regs 4 = .inl 2
  mass : s.regs 5 = .inr (cumulative v i)
  data : ∀ j : Fin d, s.mem (2+j.val) = .inr (v j)
  prev : ∀ j, i = j+1 → s.regs 6 = .inl j ∧ s.regs 8 = .inr (cumulative v j)

def step : Block :=
  .seq (.op (.copy 6 3)) <| .seq (.op (.copy 8 5)) <| .seq (loadAt 9 9 4 3) <|
    .seq (.op (.alu .add 5 ![5,9])) (.op (.alu .wordAdd 3 ![3,1]))

theorem step_spec (h : Scan v i s) (hi : i < d) (fit : 2+d < 2^w) :
    ∃ t, Exec w step s t 6 ∧ Scan v (i+1) t := by
  let j : Fin d := ⟨i,hi⟩
  have mv (u : D) (m : u.regs 5 = .inr (cumulative v i)) :
      Exec w (.op (.copy 8 5)) u (u.set 8 (.inr (cumulative v i))) 1 := by
    apply Cslib.Program.Exec.op
    change (Op.copy (M := real) 8 5).eval w u = _
    simp [Op.eval,Data.move,m,admissible,model,real]
  refine ⟨_,thenDo 5 (exec_copy h.idx (by omega)) <|
    thenDo 4 (mv _ h.mass) <|
    thenDo 2 (exec_loadFieldAt (a := 2) (i := i) (x := v j) (by exact h.base)
      (by exact h.idx) (by omega) (by exact h.data j)) <|
    thenDo 1 (exec_add (x := cumulative v i) (y := v j) (by exact h.mass) rfl)
      (exec_wordAdd (u := i) (v := 1) (by exact h.idx) (by exact h.one) (by omega)),
    h.one,h.len,rfl,h.base,?_,h.data,?_⟩
  · exact congrArg Sum.inr (cumulative_step v j).symm
  intro k hk
  obtain rfl := Nat.succ.inj hk
  exact ⟨rfl,rfl⟩

def total : Block := .loop (belowLength 3 2) step

theorem total_spec (h : Scan v 0 s) (fit : 2+d < 2^w) :
    ∃ t, Exec w total s t (d*8+2) ∧ Scan v d t ∧ t.mem = s.mem := by
  obtain ⟨t,run,done⟩ := scanExact (body := step) 3 2 (by omega : d < 2^w)
    (Scan v) (fun _ _ x => ⟨x.idx,x.len⟩) h (fun _ _ x hi => step_spec x hi fit)
  exact ⟨t,run,done,(Frame.scratch run.within Set.univ (by decide)).mem_eq⟩

def seek : Block := .loop (.test .lt ![5,7]) step

theorem seek_spec {u : ℝ} (h : Scan v i s) (target : s.regs 7 = .inr u)
    (fit : 2+d < 2^w) (j : Fin d) (hi : u ≤ cumulative v (j.val+1))
    (lo : ∀ k ≤ j.val, cumulative v k < u) (gap : ℕ) (eq : i+gap = j.val+1) :
    ∃ t, Exec w seek s t (8*gap+2) ∧ Scan v (j.val+1) t := by
  induction gap generalizing i s with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨_,.loop_exit ((lt_eval w h.mass target).trans (by simp [hi])),h⟩
  | succ gap ih =>
    obtain ⟨t,work,ht⟩ := step_spec h (by omega) fit
    have fr := Frame.scratch work.within {3,5,6,8,9} (by decide)
    obtain ⟨a,rest,done⟩ := ih ht ((fr.reg 7 (by decide)).trans target) (by omega)
    rw [show 8*(gap+1)+2 = 6+(8*gap+2)+2 by omega]
    exact ⟨a,.loop_iter ((lt_eval w h.mass target).trans (by simp [lo i (by omega)])) work rest,done⟩

end
end RAMLib.Weighted

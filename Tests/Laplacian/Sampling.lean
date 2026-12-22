import Algorithms.Laplacian.Sampling.Clique.Work
import Mathlib.Tactic.FinCases

namespace GraphAlgorithms.Elim.Checks
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
open Quantile

/-- The second weighted and first uniform cuts lie exactly on boundaries. -/
def exampleStar : Star 3 where
  input := ⟨2,![1,3],![0,1/4],![1/2,0],
    by intro i; fin_cases i <;> norm_num,
    by intro i; fin_cases i <;> norm_num [Set.mem_Ico],
    by intro i; fin_cases i <;> norm_num [Set.mem_Ico]⟩
  ends := ![0,2]

theorem pairs : exampleStar.input.pairs = (![(0,1),(1,0)] : Tape 2) := by
  funext i
  apply Prod.ext
  · apply (exampleStar.input.pick_iff false i _).mpr
    change Fin 2 at i
    dsimp only [exampleStar,Input.weight,Input.tape]
    fin_cases i <;> simp only [InBin,cum,Fin.sum_univ_two] <;> norm_num
  · apply (exampleStar.input.pick_iff true i _).mpr
    change Fin 2 at i
    dsimp only [exampleStar,Input.weight,Input.tape]
    fin_cases i <;> simp only [InBin,cum,Fin.sum_univ_two] <;> norm_num

theorem probability : prob exampleStar.input.w exampleStar.input.pairs = 3/64 := by
  rw [pairs]
  change prob (![1,3] : Vec 2) (![(0,1),(1,0)] : Tape 2) = _
  norm_num [prob,Fin.prod_univ_two,GraphAlgorithms.CliqueSample.mass,GraphAlgorithms.CliqueSample.total,Fin.sum_univ_two]

theorem result : Clique.answer exampleStar = ([0,2],[2,0],[3/4,3/4]) := by
  dsimp only [Clique.answer,COO.triples,Graph.coords,Star.result,Star.edge]
  rw [pairs]
  unfold exampleStar
  norm_num [indices,Star.choose,List.ofFn_succ]

theorem two_edges {w : ℕ} (hw : 8 ≤ w) :
    ∃ b, ExecutesSlice (M := real) w (Clique.main.program 5)
      (State.initList (.inl 0) ((Clique.enc 3).encode exampleStar))
      (COO.triplesEnc.encode ([0,2],[2,0],[3/4,3/4])) b ∧ b ≤ 197 := by
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  let s := MatrixAlgorithms.initial ((Clique.enc 3).encode exampleStar)
  have fit : Clique.base exampleStar.input.n+4*exampleStar.input.n+3 < 2^w :=
    lt_of_lt_of_le (by decide) room
  obtain ⟨d,start,h,_⟩ := Clique.start_spec (a := exampleStar) (s := s) rfl (initial_slice _)
    (lt_of_lt_of_le (by decide) room)
  have wide : 3 ≤ 2^w := by omega
  obtain ⟨t,⟨b,le,run⟩,out⟩ := Clique.full_spec h fit wide
  have yes := wordLt_eval (Nat.two_pow_pos w) (lt_of_lt_of_le
    (by decide : exampleStar.input.n < 2^8) room) h.zero h.len
  have exec : Exec w Clique.main s t (10+(b+1)) :=
    start.seq (.branch_pos (yes.trans (by decide)) run)
  rw [← result]
  refine ⟨_,(out.slice fit wide).halt exec (lt_of_lt_of_le (by decide) room),?_⟩
  change b ≤ 27+2*(59+20*Nat.clog 2 2) at le
  rw [show Nat.clog 2 2 = 1 by rw [Nat.clog_of_two_le (by decide) (by decide)]; norm_num] at le
  omega

def isolate : Star 0 :=
  ⟨⟨0,0,0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,Fin.elim0⟩

theorem empty_batch {w p : ℕ} {s : D} (h : Clique.Source isolate p s) (fit : p+3 < 2^w) :
    ∃ t, Exec w Clique.program s t 12 ∧ Clique.Result isolate p s t := by
  obtain ⟨t,run,out⟩ := Clique.isolate_spec h fit rfl
  have no := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) h.zero h.len
  exact ⟨_,.branch_neg (no.trans rfl) run,out⟩

theorem isolate_mass : prob isolate.input.w isolate.input.pairs = 1 := by
  simp [isolate,prob]

end
end GraphAlgorithms.Elim.Checks

import GraphAlgorithms.Banked.EliminationWork
import GraphAlgorithms.SampledFactor
import Mathlib.Tactic.FinCases

namespace GraphAlgorithms.Elim.Checks
open RealRAM
noncomputable section
open Quantile

/-- The second weighted and first uniform cuts lie exactly on boundaries. -/
def exampleStar : RAM.Star 3 where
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

theorem two_edges (s : Memory) (h : (RAM.Source 3).holds exampleStar s) :
    let r := RealRAM.run RAM.program emptyEnv s
    RAM.Cell r.value 0 (⟨0,2,3/4,by norm_num⟩ : Edge 3) ∧
      RAM.Cell r.value 1 (⟨2,0,3/4,by norm_num⟩ : Edge 3) ∧
      r.usage.steps ≤ 319 ∧ r.usage.peakNat ≤ 17 := by
  obtain ⟨out,tm,pk⟩ := RAM.measured_batch _ s h
  have eq (i : Fin 2) :
      RAM.Cell (RealRAM.run RAM.program emptyEnv s).value i
        (RAM.choose exampleStar (exampleStar.input.pairs i)) := out.2 i
  rw [pairs] at eq
  have a := eq 0
  have b := eq 1
  norm_num [RAM.Cell,RAM.choose,exampleStar] at a b
  have c : height 2 = 1 := by
    rw [height,Nat.clog_of_two_le (by decide) (by decide)]
    norm_num
  change _ ≤ batchCost 2 at tm
  change _ ≤ max 3 (peak 2) at pk
  unfold batchCost at tm
  unfold peak at pk
  rw [c] at pk
  unfold height at c
  rw [c] at tm
  exact ⟨⟨a.1,a.2.1,a.2.2.trans (show (1:ℝ)*3/(1+3) = 3/4 by norm_num)⟩,
    ⟨b.1,b.2.1,b.2.2.trans (show (3:ℝ)*1/(3+1) = 3/4 by norm_num)⟩,tm,pk⟩

def isolate : RAM.Star 0 :=
  ⟨⟨0,0,0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,Fin.elim0⟩

theorem empty_batch (s : Memory) (h : (RAM.Source 0).holds isolate s) :
    let r := RealRAM.run RAM.program emptyEnv s
    r.usage.steps = 21 ∧ r.usage.peakNat ≤ 17 := by
  have x := RAM.measured_batch _ s h
  have zero : s.nat 8 0 = 0 := h.1.1
  refine ⟨?_,x.2.2.trans ?_⟩
  case refine_2 => change max 0 (peak 0) ≤ 17; simp [peak,height]
  simp [RAM.program,program,phase,scan,count,RAM.emit,Code.run,NatExpr.eval,NatExpr.read,
    Usage.append,zero,iterations,Memory.write]
  rfl

theorem isolate_mass : prob isolate.input.w isolate.input.pairs = 1 := by
  simp [isolate,prob]

end
end GraphAlgorithms.Elim.Checks

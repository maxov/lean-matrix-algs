import Applications.Cut.Uniform.Rounding.Run
import Applications.Cut.Uniform.Family.Bounds
import Algorithms.Graph.Examples.Theory.Path

/-! All three path edges have the same weight. The strict scan must
discard the entire tie even though the first scan merges three times. -/
noncomputable section
namespace UniformCut.Checks
open GraphAlgorithms GraphAlgorithms.Electrical RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic MatrixAlgorithms

private theorem path_connected : Network.Connected (List.finRange 3) path.src path.dst := by
  intro p same i hi j
  have a : p 0 ↔ p 1 := same 0 (List.mem_finRange _)
  have b : p 1 ↔ p 2 := same 1 (List.mem_finRange _)
  have c : p 2 ↔ p 3 := same 2 (List.mem_finRange _)
  fin_cases i <;> fin_cases j <;> simp_all

example : (Kruskal.sweep path 0 [2,1,0]).level = 1 := by
  apply Kruskal.threshold path (· = 0)
  · simp [Kruskal.Descending,path]
  · intro e; fin_cases e <;> simp
  · intro e; exact zero_lt_one
  · exact ⟨0,1,rfl,by decide⟩
  · intro e h; exact (lt_irrefl (1:ℝ) h).elim
  intro p h i j
  have same := path_connected p (fun e _ => h e le_rfl)
  exact ⟨fun hi => same i hi j,fun hj => same j hj i⟩

example (i : Fin 4) : (Kruskal.sweep path 1 [2,1,0]).sets.rep i = i := by
  simp [Kruskal.sweep,Kruskal.step,path,Kruskal.start,RAMLib.Sequence.DisjointSets.singletons]

example :
    ∃ (t : ℝ) (F : Sides.Side ℝ (List.finRange 4))
      (cert : Clipping.Certificate (List.finRange 4) (List.finRange 3) path.src path.dst path.weight t F)
      (d : D) (j : ℕ),
      Prepared path 43 cert d ∧
      ExecutesSlice (M := real) 40 (preprocess.program 0) (.initList (.inl 0) path.network.rawCells)
        (Work.roundedNetwork path.src path.dst cert).rawCells j ∧ j ≤ 10767 := by
  obtain ⟨_,t,F,cert,d,j,_,data,run,time⟩ := preprocess_run path (by decide)
    (by intro e; fin_cases e <;> decide) (fun _ => zero_lt_one) path_connected (by decide)
    (by decide : Cslib.WordRAM.logWidth 10 (4+3+1) ≤ 40)
  exact ⟨t,F,cert,d,j+1,data,run,time⟩

/-- The full fair-bit program includes failures during setup, repeated
solves and final scoring in this single bound. -/
example : (Family.execute path).expectReal (fun a =>
    a.result.elim 1 (fun y => RAMLib.Random.miss (Hierarchy.Answer path (Family.width 4 3) y))) ≤
    1/64 := by
  have edges : ∀ e, path.src e ≠ path.dst e := by intro e; fin_cases e <;> decide
  have pos : ∀ e, 0 < path.weight e := fun _ => zero_lt_one
  have distinct : path.NoParallelEdges := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [path]
  obtain ⟨_,_,verified⟩ := Family.verified_simple
  obtain ⟨_,_,ok⟩ := verified path (by decide) edges distinct pos
    ((connected_iff path edges pos).mp path_connected)
  apply ok.2.2.2.trans
  norm_num

end UniformCut.Checks

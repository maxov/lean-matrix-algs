import Applications.Cut.Uniform.Family.Sizes
import Applications.Cut.Uniform.Family.Workspace
import Applications.Cut.Uniform.Family.Run
import Algorithms.Graph.Basic.Theory.Parallel
import Mathlib.Data.Nat.Choose.Bounds

/-! Uniform resource bounds for the dimension-indexed algorithm.
The constants are independent of both the graph and its capacities. -/
noncomputable section
namespace UniformCut.RAM.Family
open RAMLib.Growth Work GraphAlgorithms

namespace Dimensions
theorem program_poly : Poly fun d => (program d.n d.m).size := by
  obtain ⟨c,h⟩ := program_size
  exact ((Polynomial.const c).mul (bits_log.poly.pow 2)).mono (fun d => h d.n d.m)

theorem limit_poly : Poly fun d => limit d.n d.m := by
  have hs := ((base_poly.add n_poly).add coo).add m_poly
  have hl := ((bits_log.mul 13).add (Logarithmic.const 2)).poly
  exact (program_poly.max hl).max (hs.max (supremum required_poly))

theorem width_log : Log fun d => width d.n d.m := by
  simp only [width,Fintype.card_fin]
  exact ticket_log.max (limit_poly.log.add (Logarithmic.const 1))

end Dimensions

theorem word_width : ∃ C : ℕ, ∀ n m, 2 ≤ n → m ≤ n^2 → width n m ≤ C*bits n := by
  obtain ⟨C,h⟩ := Dimensions.width_log
  exact ⟨C,fun n m hn density => h ⟨n,m,0,hn,density,Nat.zero_le _⟩⟩

/-- The instruction list used by `execute`, including the final halt. -/
theorem program_length : ∃ C : ℕ, ∀ n m,
    ((program n m).program 8).length ≤ C*(bits n)^2 := by
  obtain ⟨C,h⟩ := program_size
  refine ⟨C+1,fun n m => ?_⟩
  simp only [RAMLib.Online.Flat.Block.program,List.length_append,List.length_singleton,
    RAMLib.Online.Flat.Block.length,Nat.succ_mul]
  exact Nat.add_le_add (h n m) (Nat.pow_pos (Nat.succ_pos _))

/-- The size-bounded version also admits parallel edges. -/
theorem verified : ∃ C D : ℕ, ∀ {n m : ℕ} (G : GraphAlgorithms.Graph n m), 2 ≤ n →
    (∀ e, G.src e ≠ G.dst e) → (∀ e, 0 < G.weight e) →
    (∀ S, Cut.Valid S → 0 < Cut.capacity G S) → m ≤ n^2 →
    ((program n m).program 8).length ≤ C*(bits n)^2 ∧ width n m ≤ D*bits n ∧ Correct G := by
  obtain ⟨C,size⟩ := program_length
  obtain ⟨D,word⟩ := word_width
  exact ⟨C,D,fun G hn edges pos connected density =>
    ⟨size _ _,word _ _ hn density,correct G hn edges pos connected density⟩⟩

/-- For simple weighted graphs the endpoint pairs supply the edge bound. -/
theorem verified_simple : ∃ C D : ℕ, ∀ {n m : ℕ} (G : GraphAlgorithms.Graph n m), 2 ≤ n →
    (∀ e, G.src e ≠ G.dst e) → G.NoParallelEdges → (∀ e, 0 < G.weight e) →
    (∀ S, Cut.Valid S → 0 < Cut.capacity G S) →
    ((program n m).program 8).length ≤ C*(bits n)^2 ∧ width n m ≤ D*bits n ∧ Correct G := by
  obtain ⟨C,D,run⟩ := verified
  exact ⟨C,D,fun G hn edges distinct pos connected =>
    run G hn edges pos connected ((distinct.edge_count_le edges).trans (Nat.choose_le_pow _ _))⟩

end UniformCut.RAM.Family

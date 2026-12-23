import Algorithms.Laplacian.Schur.Machine.Work
import Algorithms.Graph.Basic.Theory.Approximation
import Applications.Cut.Uniform.Solver.Dense

/-! Exact elimination starting from the graph, the shift vector and the
right-hand side. The caller does not supply a factor or a solution. -/
namespace UniformCut.RAM.Exact
noncomputable section
open GraphAlgorithms GraphAlgorithms.Schur GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.SparseFactor Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {n m w : ℕ} (G : GraphAlgorithms.Graph n m) (d b : Vec n)

/-- More than one RHS can be solved using this prepared data. -/
theorem builder {s : D} (pos : ∀ i, 0 < d i) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (LapMatrix.sysEnc.encode ⟨⟨n,m,G,d⟩,b⟩))
    (room : endAt n m < 2^w) :
    ∃ t F, ExecWithin w setup s t (setupTime n m (n*n)) ∧
      Prepared (storedAt n m) F t ∧ Good F (system G d) ∧ F.ops.length ≤ n*n ∧
      t.regs 15 = .inl (LapMatrix.rhs false n m) ∧
      OutputsSlice t.mem 0 (LapMatrix.sysEnc.encode ⟨⟨n,m,G,d⟩,b⟩) := by
  have net := system_network G d (fun i => (pos i).le)
  obtain ⟨t,run,stored,src,same,_⟩ := setup_spec (a := ⟨⟨n,m,G,d⟩,b⟩) net zero data room
  refine ⟨_,_,run.mono ?_,stored,packed_good net (system_strict _ _ pos),packed_length net,src,same⟩
  change setupTime n m (packed net).ops.length ≤ _
  rw [setup_price,setup_price]
  have := packed_length net
  omega

/-- Includes the halt. The branch that skips a zero edit can finish earlier. -/
def Returns (w : ℕ) (y : Vec n) (budget : ℕ) : Prop :=
  ∃ j, ExecutesSlice (M := real) w (solveFactor.program 16)
    (.initList (.inl 0) (LapMatrix.sysEnc.encode ⟨⟨n,m,G,d⟩,b⟩))
    (vectorEnc.encode (List.ofFn y)) j ∧ j ≤ budget

theorem solve (pos : ∀ i, 0 < d i) (hw : Cslib.WordRAM.logWidth 9 (n^3+m) ≤ w) :
    ∃ y, Returns G d b w y (cost n m+1) ∧ system G d *ᵥ y = b := by
  have net := system_network G d (fun i => (pos i).le)
  exact ⟨_,execute (a := ⟨⟨n,m,G,d⟩,b⟩) net hw, packed_solve net (system_strict _ _ pos) b⟩

theorem sdd_solve (pos : ∀ i, 0 < d i) (hw : Cslib.WordRAM.logWidth 9 (n^3+m) ≤ w) :
    ∃ y, Returns G d b w y (cost n m+1) ∧ Correct G d b y := by
  obtain ⟨y,run,eq⟩ := solve G d b pos hw
  exact ⟨_,run,exact_correct G pos eq⟩

/-- No connectedness assumption or choice of additive constants. -/
theorem lap_solve (compatible : ∃ x, G.lap *ᵥ x = b)
    (hw : Cslib.WordRAM.logWidth 9 (n^3+m) ≤ w) :
    ∃ y, Returns G 0 b w y (cost n m+1) ∧ G.lap *ᵥ y = b := by
  have z : system G 0 = G.lap := by simp [system]
  have net := system_network G 0 (fun _ => le_rfl)
  have c : ∃ x, system G 0 *ᵥ x = b := by rw [z]; exact compatible
  exact ⟨_,execute (a := ⟨⟨n,m,G,0⟩,b⟩) net hw, by rw [← z]; exact packed_consistent net c⟩

theorem lap_relative (compatible : ∃ x, G.lap *ᵥ x = b)
    (hw : Cslib.WordRAM.logWidth 9 (n^3+m) ≤ w) :
    ∃ y, Returns G 0 b w y (cost n m+1) ∧ ∀ ε : ℝ, 0 ≤ ε → G.Relative b y ε := by
  obtain ⟨y,run,eq⟩ := lap_solve G b compatible hw
  exact ⟨_,run,fun _ => G.relative_of_exact eq⟩

theorem sdd_work : UniformSearchComputableInOLogWord LapMatrix.sysEnc vectorEnc
    (fun a => ∀ i, 0 < a.x i) (fun a l => ∃ y, l = List.ofFn y ∧ Correct a.G a.x a.b y)
    LapMatrix.System.size (· + 1) := by
  apply Machine.work
  intro a pos
  have net := system_network a.G a.x (fun i => (pos i).le)
  exact ⟨net,_,rfl,exact_correct _ pos (packed_solve net (system_strict _ _ pos) _)⟩

theorem cubic {α : Type} (L : Filter α) (n m : α → ℕ) :
    Asymptotics.IsBigO L (fun a => ((cost (n a) (m a)+1 : ℕ) : ℝ))
      (fun a => ((1 + m a + n a ^ 3 : ℕ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (162 : ℝ)
  filter_upwards with a
  simp only [Real.norm_natCast]
  have := Elimination.cubic_terms (n a)
  unfold cost
  norm_cast
  omega

end
end UniformCut.RAM.Exact

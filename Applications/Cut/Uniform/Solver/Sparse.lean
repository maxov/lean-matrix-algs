import Algorithms.Laplacian.Solve.Refinement.LocalSolve
import Applications.Cut.Uniform.Solver.Dense
import Applications.Cut.Uniform.Rounding.Theory.Precision

/-! The sparse solver targets the paper's relative energy condition.
It never assumes exact voltages or an exact inverse in memory. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms GraphAlgorithms MatrixAlgorithms.SparseFactor Matrix
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m) {d : Vec n} {L D W : ℝ}

theorem energy_eq_quad (d x : Vec n) :
    SDD.energy (List.finRange n) (List.finRange m) G.src G.dst d G.weight x x =
      quad (system G d) x := by
  simp only [SDD.energy, Spectral.form, CutCertificate.total_finRange,
    system_energy, GraphAlgorithms.Graph.energy_eq, diagEnergy, sq]

theorem factor_approx (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (F : Factor n) (good : Good F (system G d)) (p : ℕ) :
    SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs
      (iterate F (system G d) rhs (4*p)) ((2:ℝ)^p)⁻¹ := by
  let A := system G d
  let x := A⁻¹ *ᵥ rhs
  have sol : A *ᵥ x = rhs := by
    have unit : IsUnit A.det := sdd_isUnit G box
    unfold x
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A unit, one_mulVec]
  refine ⟨x, (mulVec_eq_applyM G d x).symm.trans sol, ?_⟩
  rw [energy_eq_quad, energy_eq_quad]
  simpa only [one_div, inv_pow] using! accuracy F A (system_symm G d) good sol p

open GraphAlgorithms.Refinement
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

/-- The two uniform routines meet the same paper-level relation. -/
def ApproxAnswer (a : Problem) (l : List ℝ) := ∃ y, l = List.ofFn y ∧
  SDD.Approx (List.finRange a.n) (List.finRange a.m) a.G.src a.G.dst a.x a.G.weight a.b y
    ((2:ℝ)^a.bits)⁻¹

theorem of_factor {a : Problem} (box : SDD.Bounds a.x a.G.weight L D W)
    (F : Factor a.n) (good : Good F a.A) :
    ApproxAnswer a (List.ofFn (answer a F.raw)) := by
  rw [answer_eq]
  exact ⟨_,rfl,factor_approx _ box _ F good _⟩

theorem sparse_work : UniformSearchComputableInOLogWord supplied vectorEnc
    (fun a => (∃ L D W, SDD.Bounds a.x a.G.weight L D W) ∧
      ∃ F : Factor a.n, a.factor = F.raw ∧ Good F a.A)
    (fun a => ApproxAnswer a.toProblem) extent id := by
  apply query_work
  rintro a ⟨⟨_,_,_,box⟩,F,eq,good⟩
  rw [eq]
  exact of_factor box F good

theorem dominant_work : UniformSearchComputableInOLogWord Refinement.enc vectorEnc
    (fun a => (∃ L D W, SDD.Bounds a.x a.G.weight L D W) ∧ ∀ i, a.G.degree i ≤ a.x i)
    ApproxAnswer localVolume id := by
  apply local_work
  rintro a ⟨⟨_,_,_,box⟩,dom⟩
  rw [local_eq a box.pos]
  exact of_factor box _ (local_good _ _ box.pos dom)

variable {w : ℕ}

/-- From the ordinary graph, shifts, RHS, bit count and a supplied factor. -/
theorem sparse_query (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (F : Factor n) (good : Good F (system G d)) (p : ℕ)
    (hw : Cslib.WordRAM.logWidth 8 (volume n m F.ops.length p) ≤ w) :
    let a : Problem := ⟨⟨⟨n,m,G,d⟩,rhs⟩,p⟩
    ∃ y j, ExecutesSlice (M := real) w (Refinement.query.program 17)
      (.initList (.inl 0) (supplied.encode ⟨a,F.raw⟩)) (vectorEnc.encode (List.ofFn y)) j ∧
      j ≤ cost n m F.ops.length p+1 ∧
      SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ((2:ℝ)^p)⁻¹ := by
  intro a
  have start : Refinement.entry w ⟨a,F.raw⟩ (initial (supplied.encode ⟨a,F.raw⟩)) :=
    ⟨rfl,initial_slice _,enough a F.raw hw⟩
  obtain ⟨j,run,le⟩ := Refinement.time.executesSlice start
    (lt_of_lt_of_le (by decide : Refinement.query.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))
  refine ⟨answer a F.raw,j,run,le,?_⟩
  rw [answer_eq]
  exact factor_approx G box rhs F good p

/-- Specialize to the stopping precision of the rate and walk algorithms. -/
theorem sparse_precision (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (F : Factor n) (good : Good F (system G d)) (p j : ℕ)
    (hw : Cslib.WordRAM.logWidth 8 (volume n m F.ops.length (Conditioning.solverBits p j)) ≤ w) :
    let a : Problem := ⟨⟨⟨n,m,G,d⟩,rhs⟩,Conditioning.solverBits p j⟩
    ∃ y t, ExecutesSlice (M := real) w (Refinement.query.program 17)
      (.initList (.inl 0) (supplied.encode ⟨a,F.raw⟩)) (vectorEnc.encode (List.ofFn y)) t ∧
      t ≤ cost n m F.ops.length (Conditioning.solverBits p j)+1 ∧
      SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y
        (Conditioning.accuracy p j) :=
  sparse_query G box rhs F good _ hw

/-- A successful builder and the query execute on a shared memory. -/
theorem build_and_query {a : Problem} (box : SDD.Bounds a.x a.G.weight L D W)
    {s : MatrixAlgorithms.D} {builder : Block} {budget z : ℕ}
    (ready : ∃ t F, ExecWithin w builder s t budget ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧ OutputsSlice t.mem (cache a) (packed a F.raw) ∧
      F.ops.length ≤ z ∧ room a F.raw w ∧ Good F a.A) :
    ∃ t F y, ExecWithin w (.seq builder Refinement.query) s t (budget+cost a.n a.m z a.bits) ∧
      slice 17 vectorEnc w (List.ofFn y) t ∧
      SDD.Approx (List.finRange a.n) (List.finRange a.m) a.G.src a.G.dst a.x a.G.weight a.b y
        ((2:ℝ)^a.bits)⁻¹ ∧ OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (packed a (Factor.raw F)) := by
  obtain ⟨t,F,run,good,out,same,store⟩ := Refinement.build_and_query
    (post := fun F => Good F a.A) ready
  exact ⟨_,_,_,run,out,factor_approx a.G box _ F good _,same,store⟩

theorem dominant_solve (box : SDD.Bounds d G.weight L D W) (dom : ∀ i, G.degree i ≤ d i)
    (rhs : Vec n) (p : ℕ) (hw : Cslib.WordRAM.logWidth 9 (volume n m 0 p) ≤ w) :
    let a : Problem := ⟨⟨⟨n,m,G,d⟩,rhs⟩,p⟩
    ∃ y j, ExecutesSlice (M := real) w (standalone.program 17)
      (.initList (.inl 0) (Refinement.enc.encode a)) (vectorEnc.encode (List.ofFn y)) j ∧
      j ≤ standaloneTime n m p+1 ∧
      SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ((2:ℝ)^p)⁻¹ := by
  intro a
  obtain ⟨j,run,le⟩ := computes.executesSlice (local_init a hw)
    (lt_of_lt_of_le (by decide : standalone.size < 2^9)
      (Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right 9 (Nat.succ_pos _)).trans hw)))
  refine ⟨answer a (localData a),j,run,le,?_⟩
  rw [local_eq a box.pos,answer_eq]
  exact factor_approx G box rhs _ (local_good G d box.pos dom) p

end
end UniformCut.RAM

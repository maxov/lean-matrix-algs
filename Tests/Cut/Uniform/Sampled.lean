import Applications.Cut.Uniform.Solver.Sampled

/-! A complete solve without a spectral promise or a preloaded factor. -/
namespace UniformCut.SampledChecks
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim.Incidence GraphAlgorithms.Elim MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur

variable (G : GraphAlgorithms.Graph 1 0)

theorem pos : ∀ i : Fin 1, 0 < (1 : Vec 1) i := fun _ => one_pos

theorem first_pivot (w : Incidence.Supply 2 1) :
    (Incidence.outcome G 1 pos (by decide : 0 < 1) w).diag (Fin.succ 0) = 1 := by
  let A := grounded G 1 (fun i => (pos i).le)
  let a := GraphAlgorithms.Elim.setup G 1 pos 1 (by decide)
  have eq : a.mat = A.lap := by
    simp only [a,A,GraphAlgorithms.Elim.setup,Store.mat,system,Elim.initial,split_lap]
    rw [show Matrix.diagonal (0 : Vec 2) = 0 by ext; simp [Matrix.diagonal_apply],zero_add]
  have val : a.pivot (Fin.succ 0) = 1 := by
    rw [Store.pivot_eq,eq]
    change restrict A.lap 0 0 = 1
    rw [restrict_grounded]
    simp [system,GraphAlgorithms.Graph.lap]
  rw [Incidence.outcome,Incidence.follow,Incidence.follow]
  have only : ∀ i : Fin (0+1), i = (0 : Fin 1) := by decide
  simp only [Store.step,only,Function.update_self]
  exact val

theorem singleton (u : Supply 2 1) (b : Vec 1) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (Machine.scale 1 0 1 3) ≤ w) :
    let a := Machine.request G 1 pos (by decide : 0 < 1) b 3 u
    ∃ y j, ExecutesSlice (M := real) w (Machine.solve.program 17)
      (.initList (.inl 0) (Machine.enc.encode a)) (vectorEnc.encode (List.ofFn y)) j ∧
      j ≤ 2182 ∧ SDD.Approx (List.finRange 1) (List.finRange 0) G.src G.dst 1 G.weight b y (1/8) := by
  intro a
  let box : SDD.Bounds (1 : Vec 1) G.weight 1 1 1 :=
    ⟨one_pos,one_pos,zero_le_one,fun _ => ⟨le_rfl,le_rfl⟩,fun i => Fin.elim0 i⟩
  let F : Factor 1 := ⟨[],fun _ => 2,fun _ => by norm_num⟩
  have good : Good F (system G 1) := by
    intro x
    simp [F,transposed,MatrixAlgorithms.SparseFactor.run,system_energy,diagEnergy,GraphAlgorithms.Graph.energy_eq]
    constructor <;> nlinarith [sq_nonneg (x 0)]
  rw [show (1:ℝ)/8 = (2^3)⁻¹ by norm_num]
  obtain ⟨wide,fit,bits⟩ := Machine.fits_width a hw
  have src := Machine.unpack a rfl (initial_slice _) wide fit
  obtain ⟨d,f,run,out,cap,data,stored,_,zero⟩ := Machine.builder_spec pos a.positive src
  have forced (g : Raw 1 1) (rep : Machine.Represents (outcome G 1 pos (by decide : 0 < 1) u) g) :
      F.raw = g := by
    obtain ⟨_,l,piv⟩ := g
    have empty : l = [] := by
      cases l with
      | nil => rfl
      | cons e _ => exact (e.distinct (Subsingleton.elim _ _)).elim
    have same : piv = fun _ => 2 := by
      funext i
      exact (rep.pivot i).trans (by rw [Subsingleton.elim i 0,first_pivot,mul_one])
    rw [empty,same]
    rfl
  have raw := forced f out
  have ops : f.ops = [] := congrArg Raw.ops raw.symm
  obtain ⟨t,query,ans,_⟩ := Refinement.query_spec a.toProblem f zero data stored
    ⟨Machine.room_of_cap (F := f) cap fit,bits⟩
  obtain ⟨j,le,exec⟩ := run.seq query
  have pc : Machine.solve.size < 2^12 := by decide
  refine ⟨_,j+1,ans.halt (p := Machine.solve) exec (pc.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),?_,?_⟩
  · have path := outcome_path G 1 pos (by decide : 0 < 1) u
    have size := Machine.draws_le path (split_size _ _ _)
    simp only [GraphAlgorithms.Elim.setup,Elim.initial,zero_add,active_card] at size
    have budget := Machine.budget_le path
    rw [ops] at le
    change j ≤ Machine.budget 1 0 1 (outcome G 1 pos (by decide : 0 < 1) u)+1662 at le
    norm_num [Machine.fixed,Machine.initTime,Pool.Machine.fee,rate] at budget size
    omega
  rw [← raw,Refinement.answer_eq]
  exact RAM.factor_approx G box b F good 3

end
end UniformCut.SampledChecks

import GraphAlgorithms.Sampled.Online.Result

/-! Exact discrete-randomness formulations of Kyng–Sachdeva 3.1, 1.1
and 1.2. The word and bit variants use identical graph code. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open Matrix

def factorJob (G : Graph n m) (kind : Words.Source) (δ η : ℝ) : Job n :=
  let s := device kind n m δ η 1
  ⟨s,0,buildPlan kind n m δ η,Setup.build,7,0,Setup.start G 0 δ η 1,
    FactorRep s.width,Triangular n s.width,Approx G η s.width⟩

def solveJob (G : Graph n m) (b : Vec n) (kind : Words.Source) (δ ε : ℝ) (x : Vec n) : Job n :=
  let s := device kind n m δ (1/2) ε
  ⟨s,precision ε,queryPlan kind n m δ ε,Setup.solver,17,4,Setup.start G b δ (1/2) ε,
    SolveRep G b (precision ε) s.width,HasAnswer n s.width,Energy G x ε s.width⟩

structure Factorization (G : Graph n m) (kind : Words.Source) (δ η : ℝ) : Prop where
  result : ResultBound G δ η (factorJob G kind δ η)
  sparsity : let j := factorJob G kind δ η
    Expected j.step j.initial (fun a _ _ => triSize n j.src.width a) (150000*leading n m δ η)
  joint : let j := factorJob G kind δ η
    (Online.run j.step (j.limit m δ η) j.initial).expectReal
      (fun z => z.result.elim 1 fun a => failureIndicator
        (j.accurate a ∧ triSize n j.src.width a ≤ n+drawLimit n m (Setup.copies n δ η) (confidence n δ)))
      ≤ 1/(n:ℝ)^δ

theorem factorization (G : Graph n m) (kind : Words.Source)
    (hn : 1 < n) (hm : n ≤ 2*m) (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2) :
    Factorization G kind δ η := by
  let j := factorJob G kind δ η
  let r := Setup.copies n δ η
  let k := confidence n δ
  have v := build_spec G kind hn δ he half
  have h := ResultBound.of_verified (j := j) hn hd he hm v (build_charges hn m δ he kind)
  refine ⟨h,?_,?_⟩
  · apply Online.expected (by intros; exact Nat.cast_nonneg _)
    intro t
    exact (triangular_mean v.execution t).trans h.rates.sparse
  let f (z : Discrete.Result (n+1)) := failureIndicator (Discrete.Good G r k η z)
  let g (a : Flat.Exit 24) := failureIndicator
    (j.accurate a ∧ triSize n j.src.width a ≤ n+drawLimit n m r k)
  have ok : ∀ z a, j.rep z a → g a ≤ f z := by
    intro z a rep
    unfold f g failureIndicator
    split_ifs with bad good good
    · exact le_rfl
    · exact zero_le_one
    · have ⟨F,_,⟨C,enc,le⟩,out⟩ := rep
      apply False.elim
      apply bad
      refine ⟨v.success z a rep good.1,?_⟩
      rw [reads_size (w := j.src.width) (F := F) (C := C) ⟨out,enc⟩]
      exact le.trans (Nat.add_le_add_left good.2.1 _)
    exact le_rfl
  have deadline := h.exactProgram.execution.deadline f g
    (by intro; unfold f failureIndicator; split <;> simp)
    (by intro; unfold g failureIndicator; split <;> simp) ok _ le_rfl
  refine deadline.trans ((add_le_add (joint_good G _ v.accuracy) le_rfl).trans ?_)
  have haz : Plan.samples n m r * Setup.risk n m δ η ≤ 1/(k:ℝ) :=
    small_hazard (Setup.pos n δ he) (exponent n δ)
  have hp : 0 < k := Nat.two_pow_pos _
  have le : 7/(k:ℝ) ≤ 1/(n:ℝ)^δ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have b : 8*(n:ℝ)^δ ≤ k := large hn δ
    linarith [show 0 < (n:ℝ)^δ by positivity]
  change 3/(k:ℝ) + Plan.loss n m r k (Setup.risk n m δ η) ≤ _
  unfold Plan.loss
  simp only [div_eq_mul_inv] at haz le ⊢
  linarith

/-- Theorem 3.1 with m edge records, allowing parallel edges. -/
theorem theorem31 (G : Graph n m) (kind : Words.Source)
    (conn : G.PositiveConnected) (hn : 1 < n)
    (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2) :
    Factorization G kind δ η :=
  factorization G kind hn (Radix.vertices_le G (conn.covers hn)) hd he half

/-- Theorem 1.1 at inverse-square failure. -/
theorem theorem11 (G : Graph n m) (kind : Words.Source)
    (conn : G.PositiveConnected) (hn : 1 < n) :
    Factorization G kind 2 (1/2) :=
  theorem31 G kind conn hn (by norm_num) (by norm_num) le_rfl

/-- Theorem 1.2 with a quantified confidence exponent. The inverse is a
reference value only. It occurs in the output predicate of solveJob. -/
theorem theorem12 (G : Graph n m) (b : Vec n) (kind : Words.Source)
    (conn : G.PositiveConnected) (hn : 1 < n) (sum : ∑ i, b i = 0)
    (hd : 1 < δ) (ep : 0 < ε) :
    let B := Graph.pinv conn (by omega)
    IsMoorePenrose G.lap B ∧ ResultBound G δ (1/2) (solveJob G b kind δ ε (B *ᵥ b)) := by
  refine ⟨Graph.pinv_spec conn _,?_⟩
  exact ResultBound.of_verified hn hd (by norm_num) (Radix.vertices_le G (conn.covers hn))
    (as_inverse conn (by omega) sum (solver_spec G b kind hn δ ep)) (query_charges hn m δ ε kind)

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

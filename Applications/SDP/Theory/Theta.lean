import Algorithms.Solvers.SDP.Theory.Pattern

/-! The Lovász theta number via trace-one matrices. A nonzero entry
in either orientation marks an edge between distinct vertices. Input
diagonal entries are ignored. For an empty graph on zero vertices
we use the unique empty matrix and give it value zero. -/
namespace MatrixAlgorithms.SDP.Theta
open Ellipsoid Matrix Form Pattern
variable {n : ℕ} (A : Block n ℚ)

def edge (i j : Fin n) : Prop := i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0)

def pattern : Pattern n :=
  ⟨fun i j => decide (i = j ∨ (A i j = 0 ∧ A j i = 0)),
    fun i j => by simp only [eq_comm (a := j) (b := i),and_comm],0,cap n⟩

theorem blocked (i j : Fin n) : (pattern A).free i j = false ↔ edge A i j := by
  simp only [pattern,decide_eq_false_iff_not,not_or,not_and_or,edge,ne_eq]

def system : System (n*n) :=
  ge (Form.const 1 - ∑ i, (pattern A).entry i i) :: (pattern A).core

def objective := (pattern A).score (Matrix.of fun _ _ => 1)

def slack (n : ℕ) := (1:ℚ) / (2*cap n)

/-- Spread the unused trace uniformly over the diagonal. -/
def fill {K : Type} [Field K] (M : Block n K) :=
  M + ((1 - M.trace)/(n:K)) • (1 : Block n K)

def solve (ε : ℚ) : Option (Block n ℚ) :=
  (System.maximize (system A) (objective A).2 (cap n ^ 2)
    (slack n / System.weight (system A)) ε).map fun x => fill ((pattern A).read x)

def Feasible (X : Block n ℝ) :=
  X.PosSemidef ∧ (∀ i j, edge A i j → X i j = 0) ∧
    X.trace = if n = 0 then 0 else 1

noncomputable def value (X : Block n ℝ) := ∑ i, ∑ j, X i j

theorem objective_val (x : Pattern.Array n ℝ) :
    val (objective A) x = value ((pattern A).read x) := by
  simp [objective,val_score,value]

theorem system_margin (x : Pattern.Array n ℝ) (r : ℝ) :
    System.Margin (system A) r x ↔
      ((pattern A).read x).trace + r ≤ 1 ∧ System.Margin (pattern A).core r x := by
  simp only [system,System.Margin,List.mem_cons,or_imp,forall_and,forall_eq,
    ge_margin,val_sub,val_const,Rat.cast_one,val_sum,val_entry,trace,diag_apply,
    le_sub_iff_add_le,add_comm r]

theorem system_spec (x : Pattern.Array n ℝ) :
    System.Feasible (system A) x ↔
      ((pattern A).read x).trace ≤ 1 ∧ System.Feasible (pattern A).core x := by
  simpa [System.Margin,System.Feasible,Pencil.margin_zero] using system_margin A x 0

theorem slack_pos (n : ℕ) : 0 < slack n := by
  unfold slack
  exact div_pos zero_lt_one (mul_pos (by norm_num) (cap_pos n))

theorem seed : ∃ x, System.Margin (system A) ((slack n:ℚ):ℝ) x := by
  let r := (slack n:ℝ)
  let x : Pattern.Array n ℝ := flatten (r • (1 : Block n ℝ))
  have pos : 0 < r := Rat.cast_pos.mpr (slack_pos n)
  have eq : (pattern A).read x = r • (1 : Block n ℝ) := by
    apply read_flatten _ (PosSemidef.one.smul pos.le)
    intro i j e
    have ne := ((blocked A i j).mp e).1
    simp [ne]
  have tiny : ((n:ℝ)+1)*r = 1/2 := by
    unfold r slack cap
    push_cast
    field_simp
  have bound : |r| + r ≤ (cap n:ℝ) := by
    rw [abs_of_pos pos]
    unfold cap
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨x,?_⟩
  rw [system_margin,Pattern.margin,eq,sub_self]
  refine ⟨?_,PosSemidef.zero,fun i => ?_⟩
  · rw [trace_smul,trace_one,smul_eq_mul,Fintype.card_fin]
    linarith only [tiny]
  · simp only [x,flatten,Matrix.smul_apply,smul_eq_mul,abs_mul]
    have q : |(1 : Block n ℝ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    exact le_trans (add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) q) _) bound

theorem recover {M : Block n ℝ} (h : Feasible A M) :
    (pattern A).read (flatten M) = M := by
  apply read_flatten _ h.1
  intro i j e
  have edge := (blocked A i j).mp e
  simp [h.2.1 i j edge,edge.1]

theorem lift {M : Block n ℝ} (h : Feasible A M) :
    System.Feasible (system A) (flatten M) := by
  rw [system_spec,Pattern.feasible,recover A h]
  have tr : M.trace ≤ 1 := by rw [h.2.2]; split <;> norm_num
  have caple : M.trace ≤ (cap n:ℝ) := tr.trans (by simp [cap])
  exact ⟨tr,h.1,fun _ => (entry_bound h.1 _ _).trans caple⟩

theorem fill_embed (Q : Block n ℚ) :
    (fill Q).map (Rat.castHom ℝ) = fill (Q.map (Rat.castHom ℝ)) := by
  ext i j
  by_cases eq : i = j <;> simp [fill,eq,trace]

theorem fill_spec {x : Pattern.Array n ℝ} (hx : System.Feasible (system A) x) :
    Feasible A (fill ((pattern A).read x)) ∧
      value ((pattern A).read x) ≤ value (fill ((pattern A).read x)) := by
  obtain ⟨tr,core⟩ := (system_spec A _).mp hx
  obtain ⟨psd,_⟩ := ((pattern A).feasible _).mp core
  let M := (pattern A).read x
  have good : 0 ≤ (1 - M.trace) / (n:ℝ) :=
    div_nonneg (sub_nonneg.mpr tr) (Nat.cast_nonneg _)
  refine ⟨⟨psd.add (PosSemidef.one.smul good),fun i j he => ?_,?_⟩,?_⟩
  · have no := (blocked A i j).mpr he
    simp [fill,Pattern.read,no,he.1]
  · rw [fill,trace_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
    by_cases hz : n = 0
    · subst n
      simp [trace]
    · rw [ite_eq_right hz,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hz),add_sub_cancel]
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [fill,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg good (by rw [Matrix.one_apply]; split <;> norm_num))

/-- A rational matrix with exact trace and zero constraints whose total
sum is within ε of every feasible real matrix. -/
theorem solve_spec {ε : ℚ} (ep : 0 < ε) :
    ∃ Q, solve A ε = some Q ∧ Feasible A (Q.map (Rat.castHom ℝ)) ∧
      ∀ M, Feasible A M → value M ≤ value (Q.map (Rat.castHom ℝ)) + ε := by
  have outer : OuterBound (System.Feasible (system A)) (((cap n ^ 2 : ℚ)):ℝ) := by
    intro x hx
    rw [Rat.cast_pow]
    rw [pow_two (cap n:ℝ)]
    exact (pattern A).outer x ((system_spec A _).mp hx).2
  obtain ⟨_,start⟩ := seed A
  obtain ⟨z,ok,good,best⟩ := System.maximize_margin (system A) (objective A).2
    (pow_pos (cap_pos n) 2) (slack_pos n) ep outer start
  obtain ⟨valid,le⟩ := fill_spec A good
  refine ⟨fill ((pattern A).read z),?_,?_⟩
  · rw [solve,ok,Option.map_some]
  rw [fill_embed,←read_embed]
  refine ⟨valid,fun M hM => ?_⟩
  have cmp := best (flatten M) (lift A hM)
  have src := objective_val A (flatten M)
  rw [recover A hM] at src
  have dst := objective_val A (embed z)
  unfold val at src dst
  linarith only [src,dst,cmp,le]


def Independent (S : Finset (Fin n)) := ∀ i ∈ S, ∀ j ∈ S, ¬ edge A i j

theorem dominates {S : Finset (Fin n)} (hs : Independent A S) (nonempty : S.Nonempty) :
    ∃ M, Feasible A M ∧ value M = S.card := by
  let v := fun i => if i ∈ S then (1:ℝ) else 0
  have cp : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr nonempty
  have nn : n ≠ 0 := by
    obtain ⟨i,_⟩ := nonempty
    exact (Nat.zero_lt_of_lt i.isLt).ne'
  have pos : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  have count : ∑ i, v i = S.card := by simp [v]
  have diag : (vecMulVec v v).trace = S.card := by
    rw [←count]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ S <;> simp [v,h,vecMulVec_apply]
  refine ⟨(S.card:ℝ)⁻¹ • vecMulVec v v,⟨pos.smul (by positivity),fun i j hij => ?_,?_⟩,?_⟩
  · by_cases hi : i ∈ S
    · have hj : j ∉ S := fun h => hs i hi j h hij
      simp [vecMulVec_apply,v,hj]
    · simp [vecMulVec_apply,v,hi]
  · rw [trace_smul,diag,smul_eq_mul,inv_mul_cancel₀ cp.ne',ite_eq_right nn]
  · simp only [value,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,← Finset.mul_sum,
      ← Finset.sum_mul,count,←mul_assoc,inv_mul_cancel₀ cp.ne',one_mul]

theorem value_nonneg {X : Block n ℝ} (pos : X.PosSemidef) : 0 ≤ value X := by
  simpa [value,Matrix.mulVec,dotProduct] using
    pos.dotProduct_mulVec_nonneg (fun _ => (1:ℝ))

/-- The returned matrix and additive tolerance certify an upper bound
on the cardinality of every independent set. -/
theorem upper_certificate {ε : ℚ} (ep : 0 < ε) :
    ∃ Q, solve A ε = some Q ∧ Feasible A (Q.map (Rat.castHom ℝ)) ∧
      ∀ S, Independent A S → (S.card:ℝ) ≤ value (Q.map (Rat.castHom ℝ)) + ε := by
  obtain ⟨Q,run,hQ,best⟩ := solve_spec A ep
  refine ⟨Q,run,hQ,fun S hs => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | nonempty
  · simpa using add_nonneg (value_nonneg hQ.1) (Rat.cast_nonneg (K := ℝ) |>.mpr ep.le)
  obtain ⟨M,valid,eq⟩ := dominates A hs nonempty
  rw [←eq]
  exact best M valid

end MatrixAlgorithms.SDP.Theta

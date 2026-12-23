/-
  Construct the initial incumbent among the test cuts. All expansions and
  reciprocal capacities refer to the input graph before scale changes.
-/
import Applications.Cut.Uniform.Cut.Theory.Initial
import Applications.Cut.Uniform.Cut.Theory.Sides

namespace UniformCut.Start
open Std Lean.Grind CutCertificate Sides
variable {V I E R : Type} [DecidableEq V]

def rest : List V → List V → List V
  | vs, [] => vs
  | vs, a :: xs => rest (vs.erase a) xs

theorem partition (vs xs : List V) (hx : xs.Nodup) (contain : ∀ i, i ∈ xs → i ∈ vs) :
    vs.Perm (xs ++ rest vs xs) := by
  induction xs generalizing vs with
  | nil => exact List.Perm.rfl
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hx
    have step : ∀ i, i ∈ xs → i ∈ vs.erase x := by
      intro i hi
      have ne : i ≠ x := by intro h; subst i; exact fresh hi
      exact (List.mem_erase_of_ne ne).mpr (contain i (List.mem_cons_of_mem _ hi))
    exact (List.perm_cons_erase (contain x (List.mem_cons_self ..))).trans
      ((ih (vs.erase x) nd step).cons x)

omit [DecidableEq V] in
theorem separate (vs xs ys : List V) (nd : vs.Nodup) (part : vs.Perm (xs ++ ys)) :
    ∀ v, v ∈ ys → v ∉ xs := by
  intro v hy hx
  exact (List.nodup_append.mp (part.nodup nd)).2.2 v hx v hy rfl

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [Field R] [OrderedRing R] [DecidableEq V] in
theorem minimum (is : List I) (f : I → R) (ne : is ≠ []) :
    ∃ i, i ∈ is ∧ ∀ j, j ∈ is → f i ≤ f j := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    by_cases best : ∀ j, j ∈ is → f i ≤ f j
    · refine ⟨i, List.mem_cons_self, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with (rfl | h)
      · exact le_refl _
      · exact best j h
    · have nonempty : is ≠ [] := by
        intro eq
        subst is
        exact best (by simp)
      obtain ⟨k, hk, small⟩ := ih nonempty
      have le : f k ≤ f i := by
        apply Classical.byContradiction
        intro bad
        have ik := LinearOrder.le_of_not_lt (fun h => bad (Preorder.le_of_lt h))
        exact best (fun j hj => le_trans ik (small j hj))
      refine ⟨k, List.mem_cons_of_mem i hk, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with (rfl | h)
      · exact le
      · exact small j h

variable [DecidableLE R]

def cut (vs : List V) (es : List E) (u : E → R) (src dst : E → V)
    (S : Side R vs) : Cut V R := ⟨S.val, (cost es u src dst S.val)⁻¹⟩

variable {vs : List V} {es : List E} {u : E → R} {src dst : E → V}

omit [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
theorem cut_part (g : Graph vs es src dst) (u : E → R) (S : Side R vs) :
    vs.Perm ((cut vs es u src dst S).side ++ rest vs S.val) :=
  partition vs S.val S.property.1 (fun i _ => g.allV i)

omit [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
theorem complement_count (g : Graph vs es src dst) (S : Side R vs) :
    Initial.count R (rest vs S.val) = count R vs - count R S.val := by
  have parts := partition vs S.val S.property.1 (fun i _ => g.allV i)
  unfold count Initial.count
  rw [CutCertificate.total_perm parts, CutCertificate.total_append]
  grind

omit [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
theorem cut_balance (g : Graph vs es src dst) (u : E → R) (S : Side R vs) :
    Initial.balance (cut vs es u src dst S) (rest vs S.val) = bal R vs S.val := by
  unfold Initial.balance
  rw [complement_count g S]
  rfl

theorem normal (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (S : Side R vs) : Current.Normal es u src dst (cut vs es u src dst S) := by
  have pos := cost_pos g conn hu S
  exact ⟨S.property.1, Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr pos),
    Field.inv_mul_cancel (Preorder.ne_of_gt pos)⟩

theorem expansion (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (S : Side R vs) :
    value vs es u src dst S * (cut vs es u src dst S).invCap *
        Initial.balance (cut vs es u src dst S) (rest vs S.val) = 1 := by
  rw [cut_balance g u S]
  have pos := cost_pos g conn hu S
  have eq := Field.mul_inv_cancel (Preorder.ne_of_gt pos)
  have eq' := Field.inv_mul_cancel (Preorder.ne_of_gt S.property.2)
  unfold cut value
  change cost es u src dst S.val * (bal R vs S.val)⁻¹ *
    (cost es u src dst S.val)⁻¹ * bal R vs S.val = 1
  rw [Semiring.mul_assoc _ (bal R vs S.val)⁻¹,
     CommRing.mul_comm (bal R vs S.val)⁻¹, ← Semiring.mul_assoc, eq, Semiring.one_mul, eq']

/-- Apply the centered-indicator argument to real graph cuts. The auxiliary
    lists needed to represent complements are determined by the vertex list. -/
theorem comparison (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (test : I → Side R vs) (K H : R) (hK : 1 ≤ K) (hH : 0 ≤ H)
    (least : ∀ j, H ≤ value vs es u src dst (test j))
    (S : Side R vs) (cover : Covers vs (cut vs es u src dst S)
      (fun j => cut vs es u src dst (test j)) K) :
    H ≤ K * value vs es u src dst S := by
  have hp : 0 < count R S.val := Preorder.lt_of_lt_of_le S.property.2 (bal_le_left R vs S.val)
  have hq : 0 < Initial.count R (rest vs S.val) := by
    rw [complement_count g S]
    exact Preorder.lt_of_lt_of_le S.property.2 (bal_le_right R vs S.val)
  have part := cut_part g u S
  have lower (i : I) :
      H * (cut vs es u src dst (test i)).invCap *
        Initial.balance (cut vs es u src dst (test i)) (rest vs (test i).val) ≤ 1 := by
    have pos := (normal g conn hu (test i)).pos
    have small := OrderedRing.mul_le_mul_of_nonneg_right (least i) pos
    have b : 0 ≤ Initial.balance (cut vs es u src dst (test i)) (rest vs (test i).val) := by
      rw [cut_balance g u (test i)]
      exact Preorder.le_of_lt (test i).property.2
    have h := OrderedRing.mul_le_mul_of_nonneg_right small b
    rw [expansion g conn hu (test i)] at h
    exact h
  exact Initial.initial vs _ (rest vs S.val) _ (fun j => rest vs (test j).val)
    K H _ cover part (separate vs _ _ g.ndV part) hp hq
    (fun j => cut_part g u (test j)) (fun j => (normal g conn hu (test j)).pos)
    (expansion g conn hu S) lower (by grind) hH (Preorder.le_of_lt (value_pos g conn hu S))

/-- The finite list of tests contains an initial cut whose expansion is at
    most K times the expansion of every nontrivial competing cut. -/
theorem initial (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (is : List I) (test : I → Side R vs) (K : R)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cover : ∀ S : Side R vs, Covers vs (cut vs es u src dst S)
      (fun i => cut vs es u src dst (test i)) K) :
    ∃ i, (∀ j, value vs es u src dst (test i) ≤ value vs es u src dst (test j)) ∧
      ∀ S : Side R vs, value vs es u src dst (test i) ≤ K * value vs es u src dst S := by
  obtain ⟨i, _, least⟩ := minimum is (fun i => value vs es u src dst (test i)) ne
  have best := fun j => least j (allI j)
  exact ⟨i, best, fun S => comparison g conn hu test K _ hK
    (Preorder.le_of_lt (value_pos g conn hu (test i))) best S (cover S)⟩

end UniformCut.Start

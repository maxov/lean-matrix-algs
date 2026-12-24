module

public import Algorithms.Solvers.Ellipsoid.Theory.Run

/-! The geometric guarantees of the rational update. Both are local
to the current normal, so an adaptive sequence of cuts is allowed. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix
variable {d : ℕ} {a : Fin d → ℚ} {x : Fin d → ℝ} {e : State d}

private theorem linear_step (e : State d) (a : Fin d → ℚ) :
    (e.step a).linear =
      e.linear * shape (rate d : ℝ) (embed (direction (a ᵥ* e.factor))) := by
  simp only [State.step,State.linear,Matrix.map_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [shape,embed,vecMulVec_apply,h]

private theorem normal_ne (pos : 0 < e.linear.det) (ha : a ≠ 0) : a ᵥ* e.factor ≠ 0 := by
  have unit := e.linear.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr pos.ne')
  intro h
  have eq : embed a ᵥ* e.linear = 0 ᵥ* e.linear := by
    rw [zero_vecMul,State.linear,←embed_vecMul,h]
    ext
    simp [embed]
  have hz : embed a = 0 := vecMul_injective_of_isUnit unit eq
  exact ha (funext fun i => Rat.cast_eq_zero.mp (congrFun hz i))

theorem State.progress (hd : 0 < d) (pos : 0 < e.linear.det) (ha : a ≠ 0) :
    0 < (e.step a).linear.det ∧
      Real.log (e.step a).linear.det ≤ Real.log e.linear.det - 3*(rate d : ℝ)/8 := by
  obtain ⟨hp,hq,_⟩ := direction_spec hd (normal_ne pos ha)
  obtain ⟨rp,rs,scale⟩ := rate_spec hd
  obtain ⟨p,l⟩ := contraction rp rs scale hp hq
  rw [linear_step,det_mul,Real.log_mul pos.ne' p.ne',sub_eq_add_neg]
  exact ⟨mul_pos pos p,add_le_add_right l _⟩

theorem State.Contains.step (hx : e.Contains x) (hd : 0 < d) (pos : 0 < e.linear.det)
    (ha : a ≠ 0) (cut : embed a ⬝ᵥ (x - embed e.center) ≤ 0) :
    (e.step a).Contains x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [add_sub_cancel_left,dotProduct_mulVec,State.linear,←embed_vecMul] at cut
  obtain ⟨_,hq,good⟩ := direction_spec hd (normal_ne pos ha)
  obtain ⟨rp,rs,_⟩ := rate_spec hd
  obtain ⟨y,hy,eq⟩ := retain rp rs hu hq (good u hu cut)
  refine ⟨y,hy,?_⟩
  rw [linear_step,←mulVec_mulVec,eq,mulVec_add,mulVec_smul]
  simp only [State.step,embed_sub,embed_smul,embed_mulVec,State.linear]
  abel

theorem initial_linear (d : ℕ) (R : ℚ) :
    (initial d R).linear = (R:ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [initial,State.linear,h]

theorem initial_det (d : ℕ) (R : ℚ) : (initial d R).linear.det = (R:ℝ)^d := by
  rw [initial_linear,det_smul,Fintype.card_fin,det_one,mul_one]

theorem initial_contains {R : ℚ} (hr : 0 < R) (hx : x ⬝ᵥ x ≤ (R:ℝ)^2) :
    (initial d R).Contains x := by
  have p : 0 < (R:ℝ) := Rat.cast_pos.mpr hr
  refine ⟨(R:ℝ)⁻¹ • x,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,inv_mul_le_iff₀ p,
      inv_mul_le_iff₀ p,mul_one,←sq]
    exact hx
  · have h : embed (initial d R).center = 0 := by ext; simp [initial,embed]
    rw [h,zero_add,initial_linear,smul_mulVec,one_mulVec,smul_inv_smul₀ p.ne']

end MatrixAlgorithms.Ellipsoid

import Algorithms.Solvers.SDP.Theory.Joint

/-! The joint system is an exact extended formulation of the penalized
gap condition. The extra coordinates bound absolute residuals. -/
namespace MatrixAlgorithms.SDP.Joint
open Matrix Ellipsoid Form
variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R S ε : ℚ)
  (r : ℝ) (w : Point d n ℝ)

theorem core_margin : System.Margin (core P c R S) r w ↔
    (P.value (primal w) + w 0 • (1 : Block n ℝ) - r • (1 : Block n ℝ)).PosSemidef ∧
    (dual w - r • (1 : Block n ℝ)).PosSemidef ∧ r ≤ w 0 ∧ (dual w).trace + r ≤ S ∧
    (∀ i, |primal w i| + r ≤ R) ∧
    (∀ i, |P.residual (embed c) (dual w) i| + r ≤ aux w i) := by
  simp only [System.Margin,core,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.forall_mem_ofFn_iff,or_imp,forall_and,forall_eq,
    ge_margin,val_sub,val_add,val_const,val_coord,val_sum,y_val,diff_val]
  simp only [Pencil.Margin,primal_value,dual_value,trace,diag_apply,
    primal,aux,Function.comp_apply]
  have minus (a b : ℝ) : r ≤ b - a ↔ a + r ≤ b := by constructor <;> intro <;> linarith
  have plus (a b : ℝ) : r ≤ b + a ↔ -a + r ≤ b := by constructor <;> intro <;> linarith
  have both (a b : ℝ) : |a| + r ≤ b ↔ a + r ≤ b ∧ -a + r ≤ b := by
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  simp only [minus,plus,both,forall_and,and_assoc]

theorem system_margin : System.Margin (system P c R S ε) r w ↔
    val (gap P c R S) w + r ≤ ε ∧ System.Margin (core P c R S) r w := by
  simp [System.Margin,system,or_imp,forall_and,le_sub_iff_add_le,add_comm r]


variable {P c R S ε w}

theorem sound (hR : 0 ≤ R) (ok : System.Feasible (system P c R S ε) w) :
    P.Certificate (embed c) R S ε (primal w) (w 0) (dual w) := by
  have h : System.Margin (system P c R S ε) 0 w :=
    fun C hc => C.pencil.margin_zero.mpr (ok C hc)
  rw [system_margin,core_margin,gap_val] at h
  simp only [add_zero,zero_smul,sub_zero] at h
  obtain ⟨hg,hp,hy,ht,hc,hx,hu⟩ := h
  refine ⟨hx,ht,hp,hy,hc,?_⟩
  have bound := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i)
    (Rat.cast_nonneg.mpr hR : (0:ℝ) ≤ R)
  rw [Pencil.lower,radius]
  linarith only [hg,bound]

theorem zero {x : Fin d → ℝ} {t : ℝ} {Y : Block n ℝ}
    (h : P.Certificate (embed c) R S 0 x t Y) :
    let z := point t x (fun i => |P.residual (embed c) Y i|) Y
    System.Margin (core P c R S) 0 z ∧ val (gap P c R S) z ≤ 0 := by
  have sym : Yᵀ = Y := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.dual.isHermitian.eq
  simp only [core_margin,gap_val,primal_point,aux_point,slack_point,dual_point sym,
    zero_smul,sub_zero,add_zero]
  refine ⟨⟨h.primal,h.dual,h.slack,h.cap,h.box,fun _ => le_rfl⟩,?_⟩
  have le := h.gap
  rw [Pencil.lower,radius] at le
  linarith only [le]

end MatrixAlgorithms.SDP.Joint

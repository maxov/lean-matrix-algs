/-
  Specialize the standard-library theorem to the ordinary real numbers.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Algorithms.Cut.Uniform.Reference.Theory.Deterministic
noncomputable section
namespace UniformCut.RealCut
open CutCertificate Sides Scale

variable {V E I T : Type}

def ell (vs : List V) : ℝ := Real.log (2 * (vs.length : ℝ))
def factor (vs : List V) : ℝ := 3 * Real.sqrt (ell vs)

theorem logLaws : Weights.LogLaws Real.log :=
  ⟨fun h k => Real.log_mul h.ne' k.ne', Real.log_le_sub_one_of_pos⟩

theorem roots : CutEntropy.HasRoots ℝ :=
  fun x hx => ⟨Real.sqrt x, Real.sqrt_nonneg x, Real.mul_self_sqrt hx⟩

theorem growth : ExactEntropy.Dyadic ℝ :=
  ExactEntropy.dyadic_of_archimedean (fun z => exists_nat_gt z)

theorem count_list (xs : List V) :
    total xs (fun _ => (1:ℝ)) = (xs.length : ℝ) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, add_comm]

theorem bounds (vs : List V) (hn : 2 ≤ vs.length) :
    Parameters vs (factor vs) (ell vs) Real.log ∧ 1 ≤ 2 * factor vs := by
  have n2 : (2:ℝ) ≤ (vs.length:ℝ) := by exact_mod_cast hn
  have np : (0:ℝ) < vs.length := by linarith
  have nz : 0 < 2*(vs.length:ℝ) := by linarith
  have lb : (1:ℝ)/2 ≤ ell vs := by
    have h := Real.one_sub_inv_le_log_of_pos nz
    have aux : (2*(vs.length:ℝ))⁻¹ ≤ (1:ℝ)/2 := by
      rw [inv_le_iff_one_le_mul₀ nz]
      linarith
    unfold ell
    linarith
  have pos : 0 < ell vs := by linarith
  have sq := Real.sq_sqrt pos.le
  have rt := Real.sqrt_nonneg (ell vs)
  have a : 1 ≤ 2 * factor vs := by unfold factor; nlinarith
  refine ⟨⟨logLaws, roots, ?_, pos, growth, ?_, ?_, ?_⟩, a⟩
  · rwa [count_list]
  · rw [count_list]
    exact Real.log_le_log np (by linarith)
  · linarith
  · unfold factor
    nlinarith

/-- The double exponential eventually dominates the number of vertices. -/
theorem iter_exists (vs : List V) :
    ∃ k : ℕ, (vs.length : ℝ) ≤ (2:ℝ)^(2^k:ℕ) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (vs.length : ℝ) (by norm_num : (1:ℝ) < 2)
  exact ⟨m, hm.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self).le)⟩

def iters (vs : List V) := max 1 (Nat.find (iter_exists vs))
def tests (es : List E) (is : List I) : List (E ⊕ I) :=
  es.map Sum.inl ++ is.map Sum.inr
def rounds (js : List T) (K : ℝ) : ℕ := ⌈K * K * Real.log (2 * (js.length:ℝ))⌉₊
def uniform (es : List E) : E → ℝ := fun _ => (es.length : ℝ)⁻¹

theorem schedule (vs : List V) (es : List E) (is : List I) (K : ℝ)
    (nonempty : es ≠ []) (allE : ∀ e, e ∈ es) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K) :
    Schedule vs es (List.finRange (rounds (tests es is) K))
      (tests es is) K Real.log (uniform es) (iters vs) := by
  have head : 0 < es.length := List.length_pos_iff.mpr nonempty
  have m : 0 < (es.length:ℝ) := by exact_mod_cast head
  have len : 1 ≤ (tests es is).length := by simp [tests]; omega
  have pos : (1:ℝ) ≤ ((tests es is).length:ℝ) := by exact_mod_cast len
  have wk := Real.log_pos (show (1:ℝ) < 2*((tests es is).length:ℝ) by linarith)
  have npos : 0 < ((tests es is).length:ℝ) := by linarith
  have hk : 0 < K := by linarith
  refine ⟨List.nodup_finRange _, List.mem_finRange, List.length_pos_iff.mp len,
    ?_, ?_, ?_, fun _ => inv_pos.mpr m, ?_, ?_⟩
  · intro j
    cases j with
    | inl e => exact List.mem_append_left _ (List.mem_map.mpr ⟨e,allE e,rfl⟩)
    | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,allI i,rfl⟩)
  · rw [count_list, List.length_finRange]
    exact lt_of_lt_of_le (mul_pos (mul_pos hk hk) wk) (Nat.le_ceil _)
  · rw [count_list, count_list, List.length_finRange]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log npos (show ((tests es is).length:ℝ) ≤ 2 * _ by linarith))
      (mul_pos hk hk).le) (Nat.le_ceil _)
  · unfold uniform
    rw [total_const, count_list]
    exact inv_mul_cancel₀ m.ne'
  · rw [count_list]
    exact le_trans (Nat.find_spec (iter_exists vs)) (pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (by decide) (le_max_right 1 _)))

theorem incident {vs : List V} {es : List E} {src dst : E → V}
    (g : Graph vs es src dst) (conn : Network.Connected es src dst) (n : 2 ≤ vs.length)
    (i : V) : ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i) := by
  by_contra h
  have closed : ∀ e, e ∈ es → (src e = i ↔ dst e = i) := by
    intro e he
    exact ⟨fun hs => False.elim (h ⟨e,he,.inl hs⟩),fun hd => False.elim (h ⟨e,he,.inr hd⟩)⟩
  have same := conn (fun j => j = i) closed i rfl
  have noDup := g.ndV
  cases vs with
  | nil => simp at n
  | cons a tail =>
    cases tail with
    | nil => simp at n
    | cons b rest =>
      have hne : a ≠ b := fun hab =>
        (List.nodup_cons.mp noDup).1 (List.mem_cons.mpr (.inl hab))
      exact hne ((same a).trans (same b).symm)

def fuel (K : ℝ) : ℕ := Nat.find (pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num))

/-- A certified run, using the default round count and half-price mixture. -/
def Run [DecidableEq V] [DecidableEq E] (vs : List V) (es : List E) (src dst : E → V)
    (u : E → ℝ) (is : List I) (test : I → Side ℝ vs) (K : ℝ) :=
  Search.Run (Improves vs es src dst u (factor vs))
    (Stops vs es src dst (List.finRange (rounds (tests es is) K)) (tests es is)
      K (factor vs) (ell vs) Real.log (uniform es) u test)

variable [DecidableEq V] [DecidableEq E]
/-- The cut-family condition is a hypothesis on all zero-sum demands.
    Any completed run from the chosen initial test cut achieves the bound.
    The theorem also proves existence of at least one such run. -/
theorem uniform_sparsest_cut (vs : List V) (es : List E) (src dst : E → V)
    (u : E → ℝ) (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (g : Graph vs es src dst) (n : 2 ≤ vs.length) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (hK : 1 ≤ K)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (cover : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es u src dst S)
        (fun i => Start.cut vs es u src dst (test i)) K) :
    ∃ i, (∀ j, value vs es u src dst (test i) ≤ value vs es u src dst (test j)) ∧
    (∃ m Y, Run vs es src dst u is test K (test i) m Y ∧ m < fuel K ∧ (2:ℝ)^m ≤ K) ∧
    (∀ m Y, Run vs es src dst u is test K (test i) m Y →
      ∀ Z : Side ℝ vs, value vs es u src dst Y ≤
        8528 * (3 * Real.sqrt (Real.log (2 * (vs.length:ℝ)))) * value vs es u src dst Z) := by
  have someV : vs ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil vs someV
  obtain ⟨e,he,_⟩ := incident g conn n a
  have someE : es ≠ [] := List.ne_nil_of_mem he
  obtain ⟨par,hA⟩ := bounds vs n
  have sch := schedule vs es is K someE g.allE allI hK
  have bud : K < (2:ℝ) ^ fuel K :=
    Nat.find_spec (pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num))
  exact deterministic g par conn (incident g conn n) sch hu hA hK is test ne allI cover _ bud

end UniformCut.RealCut

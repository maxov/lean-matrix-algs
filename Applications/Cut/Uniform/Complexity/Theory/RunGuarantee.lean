/-
  One reference policy on every tape. The input assumptions no longer
  include a sampling law, a valid run, or a measurability obligation.
-/
import Applications.Cut.Uniform.Complexity.Theory.TailBudget
import Applications.Cut.Uniform.Trials.Theory.Snapped
noncomputable section
namespace UniformCut.Work
open CutCertificate Sides RealCut Observed MeasureTheory
variable {V E I : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {vs : List V} {es : List E} {src dst : E → V}
  {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

/-- A timeout, an inaccurate answer on the original graph, or an oversized
    input in any allotted call counts against the single failure budget. -/
def CertifiedRun (G : Graph vs es src dst) (u : E → ℝ) (t : ℝ) (F : Side ℝ vs)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ) (r c : ℕ) : Prop :=
  ∃ (i : I) (out : (ℕ → Draw V) → Option (Side ℝ vs)),
    (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
      value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
    (∃ plans : (ℕ → Draw V) → ℕ → Plan G,
      (∀ d d' k, (∀ j, k < j → j < limit es is K → d j = d' j) → plans d k = plans d' k) ∧
      (∀ d, Program G (Clipping.clip vs es t u) is test K i (batch V r) id
        (fun j => (plans d j,d j)) (out d))) ∧
    Tape.Produced G (Clipping.clip vs es t u) is test K i (72*r) (6*r) (tolerance r) out ∧
    (tapeLaw (drawLaw V Cauchy.law)).real
      {d | ¬Success vs es src dst u F (out d) ∨ Huge V (limit es is K) r d} ≤
        ((vs.length:ℝ)^c)⁻¹

/-- P bounds both the quality and the number of tests per vertex.
    Taking P to be a power of the bit length gives the fast schedule.
    A polynomial P gives a self-contained fallback. -/
theorem run_bound (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ Z : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst Z)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K)
    (P d c : ℕ) (small : P ≤ (2^bits vs.length)^d)
    (calls : limit es is K ≤ 5*P^3) :
    CertifiedRun G u t F is test K (precision vs.length d c) c := by
  let r := precision vs.length d c
  let N := limit es is K
  have b : bits vs.length ≤ r := precision_ge _ _ _
  have hr : 7 ≤ r := by
    have := Nat.mul_le_mul (show 4 ≤ 3*d+c+4 by omega) (bits_two n)
    exact le_trans (by norm_num : 7 ≤ 4*2) this
  have hm : 0 < es.length := by
    have h := Clipping.edges cert
    rw [count, count_list] at h
    exact_mod_cast h
  have den := cert.length_bound
  have cv := card_eq_length vs G.ndV G.allV
  have ce := card_eq_length es G.ndE G.allE
  have share' := share_pos r
  obtain ⟨pos,sep,fail⟩ := Observed.parameters vs.length es.length N (batch V r)
    (share r) (by omega) share' (power_budget b) (accuracy_budget r)
    (by simpa only [batch, probes, List.length_range] using probe_budget hm den b)
  obtain ⟨i,out,best,pol,produced,risk⟩ := Tape.snapped (q:=72*r) (J:=6*r) G n conn hu cert is test K
    ne allI hK cov Cauchy.standard (tol_pos r) (share r) _ share'.le pos sep
  rw [ce] at risk
  have large := oversized_tape (L:=N) cv b hr
  refine ⟨i,out,best,pol,produced,?_⟩
  have joint := (measureReal_union_le _ _).trans (add_le_add (risk.trans fail) large)
  refine joint.trans ?_
  have room : (4:ℝ)*N*(vs.length:ℝ)^c ≤ 2^r := by
    exact_mod_cast ample (c:=c) n small calls
  have nv : 0 < (vs.length:ℝ) := by exact_mod_cast (show 0 < vs.length by omega)
  change (N:ℝ) * (3*share r) + N * share r ≤ ((vs.length:ℝ)^c)⁻¹
  rw [show (N:ℝ) * (3*share r) + N * share r = 4*N*share r by ring, share]
  field_simp
  linarith

end UniformCut.Work

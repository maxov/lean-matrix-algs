import Algorithms.Graph.Congestion.Theory.Recursion

/-! Recursion in §5.4. A trace records every region submitted to the
cut-matching and trimming procedures. When a part is finalized we charge
its mixing in the parent region, which may intersect future calls. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (P : V → V) (φ T : ℝ)

def mixPrice := 2+(1+24*φ)*(5*T/φ)

def reduced (P : V → V) (A B : Finset V) (T : ℝ) :=
  G.weight P B ≤ (1-1/(36*T)) * G.weight P A

/-- One certificate per call, with explicit recursive depth. -/
inductive Cluster : ℕ → Finset V → (V → V) → List (Finset V) → Prop
  | zero {n A} (z : G.weight P A = 0) : Cluster n A flat []
  | both {n A R B L Q xs ys}
      (nz : G.weight P A ≠ 0)
      (cm : G.CutMatchingAt P A R φ T 2) (trim : G.Trimmed P A R B φ (1/(4*2)))
      (shrink : G.reduced P A B 2) (other : G.reduced P A (A \ B) 2)
      (left : Cluster n B L xs) (right : Cluster n (A \ B) Q ys) :
      Cluster (n+1) A (joinParts B L Q) (A :: (xs ++ ys))
  | finish {n A R B L xs}
      (nz : G.weight P A ≠ 0)
      (cm : G.CutMatchingAt P A R φ T 2) (trim : G.Trimmed P A R B φ (1/(4*2)))
      (shrink : G.reduced P A B 2)
      (done : (G.induced A).Mixing (masked (A \ B) (G.rootWeight P A) +
        masked (A \ B) ((G.induced A).incident B)) (mixPrice φ T))
      (left : Cluster n B L xs) :
      Cluster (n+1) A (joinParts B L flat) (A :: xs)

variable {G P φ T} {A B : Finset V} {Q : V → V} {n : ℕ} {xs : List (Finset V)}

theorem Cluster.output (h : G.Cluster P φ T n A Q xs) (hp : 0 ≤ φ) :
    G.OutputBound P A Q n φ := by
  induction h with
  | zero => exact OutputBound.flat _ _ _ hp _
  | both _ _ trim _ _ _ _ l r => exact l.combine trim.subset hp trim.sends r
  | finish _ _ trim _ _ _ l =>
    exact l.combine trim.subset hp trim.sends (OutputBound.flat _ _ _ hp _)

theorem Cluster.work (h : G.Cluster P φ T n A Q xs) (w : V → ℕ) :
    (xs.map (fun C => ∑ v ∈ C, w v)).sum ≤ n * ∑ v ∈ A, w v := by
  induction h with
  | zero => simp
  | @both n A R B L Q xs ys _ cm trim _ _ _ _ l r =>
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,Nat.succ_mul]
    have eq := congrArg (fun x => n*x) (sum_sdiff (f := w) trim.subset)
    simp only [mul_add] at eq
    omega
  | @finish n A R B L xs _ cm trim _ _ _ l =>
    simp only [List.map_cons,List.sum_cons,Nat.succ_mul]
    have h := l.trans (Nat.mul_le_mul_left n (sum_le_sum_of_subset trim.subset))
    omega

theorem zero_mix (z : G.weight P A = 0) {c : ℝ} (hc : 0 ≤ c) :
    G.LocalMix P A flat A c := by
  intro d _ bd S
  have h := (sum_eq_zero_iff_of_nonneg (s := A) (f := G.rootWeight P A)
    (fun v _ => G.degree_nonneg _ v)).mp z
  have eq (v) (hv : v ∈ S ∩ A) : d v = 0 := by
    have a := (mem_inter.mp hv).2
    exact abs_nonpos_iff.mp (by simpa only [G.load_flat,h v a] using bd v a)
  rw [sum_eq_zero eq,abs_zero]
  exact mul_nonneg hc (cut_nonneg _ _)

theorem finish_mix (G : Network V E) (P : V → V) (A B : Finset V) {c : ℝ}
    (h : (G.induced A).Mixing (masked (A \ B) (G.rootWeight P A) +
      masked (A \ B) ((G.induced A).incident B)) c) :
    G.LocalMix P (A \ B) flat A c := by
  apply mix_flat _ h
  intro v
  rw [Pi.add_apply]
  by_cases hv : v ∈ A \ B
  · simp only [masked,ite_eq_left hv]
    exact (G.root_compare P sdiff_subset hv).trans (by rw [G.incident_sdiff])
  simp [masked,hv]

/-- Simultaneous mixing. We use the safe depth-dependent price so that
a finalized part's parent graph need not be disjoint from descendants. -/
theorem Cluster.mix (h : G.Cluster P φ T n A Q xs) (hp : 0 < φ) (ht : 1 ≤ T) :
    G.LocalMix P A Q A (n * mixPrice φ T) := by
  have cost : 0 ≤ mixPrice φ T := by
    have : 0 < T := by linarith
    unfold mixPrice
    positivity
  induction h with
  | zero z => exact zero_mix z (by positivity)
  | @both n A R B L Q xs ys _ cm trim _ _ _ _ l r =>
    apply l.combine trim.subset r
    intro S
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left (G.split_capacity trim.subset S) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp) cost)
        (cut_nonneg _ _))
  | @finish n A R B L xs _ cm trim _ done _ l =>
    apply l.combine trim.subset (G.finish_mix P A B done)
    intro S
    have k := mul_le_mul_of_nonneg_left (G.cut_induced_mono trim.subset S)
      (show 0 ≤ n * mixPrice φ T by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem Cluster.mixes {D : ℕ} (h : G.Cluster P φ T D univ Q xs) (hp : 0 < φ) (ht : 1 ≤ T) :
    G.Mixes P Q (D * mixPrice φ T) := by
  have cp : 0 ≤ mixPrice φ T := by
    have : 0 < T := by linarith
    unfold mixPrice
    positivity
  intro d bal bd
  apply (G.routes_iff _ (by positivity)).mpr
  intro S
  have le (v : V) : G.load P univ Q v = G.degree (refineBy P Q) v := by
    simp [load,rootWeight,degree,label_eq,refine_eq]
  have a := h.mix hp ht d (fun x => by simpa using bal x)
    (fun v _ => by rw [le];exact bd v) S
  rw [inter_univ, show G.induced univ = G by simp [induced]] at a
  exact a

end GraphAlgorithms.Congestion.Network

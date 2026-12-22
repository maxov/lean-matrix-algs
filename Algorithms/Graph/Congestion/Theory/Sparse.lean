import Algorithms.Graph.Congestion.Theory.RunForest
import Algorithms.Graph.Congestion.Theory.Matching

/-! Sparsity of fractional matchings obtained by path decomposition.
Each subtraction exhausts a source, a sink or an edge. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f j : E → ℝ} {b r : V → ℝ} {s t : V} {q : ℝ}

def entries (M : V → V → ℝ) := live (fun p : V × V => M p.1 p.2)

theorem entries_augment (M : V → V → ℝ) (s t : V) (q : ℝ) :
    (entries (augment M s t q)).card ≤ (entries M).card + 1 := by
  have sub : entries (augment M s t q) ⊆ insert (s,t) (entries M) := by
    rintro ⟨x,y⟩ h
    simp [entries,augment] at *
    grind
  exact (card_le_card sub).trans (card_insert_le _ _)

omit [Fintype V] in
theorem pay_pair (eq : G.net j = pair s t q) (hq : 0 ≤ q) (S : Finset V) :
    q * |bit S s - bit S t| ≤ ∑ e, |G.cross S e| * |j e| := by
  have eq' : q * |bit S s - bit S t| = |∑ v ∈ S, G.net j v| := by
    rw [eq,pair_sum,← abs_of_nonneg hq,← abs_mul]
    simp [bit,mul_sub,mul_ite,abs_of_nonneg hq]
  rw [eq',net_sum]
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun e => G.cross S e * j e) univ

omit [Fintype V] in
theorem paid_cut (pay : ∀ i, |f i - j i| + |j i| = |f i|) (S : Finset V) :
    (∑ e, |G.cross S e| * |(f-j) e|) + (∑ e, |G.cross S e| * |j e|) =
      ∑ e, |G.cross S e| * |f e| := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.sub_apply,← mul_add,pay i]

theorem Extraction.spec {F : Finset E} {M : V → V → ℝ} {a : ℕ}
    (run : G.Extraction b r f F M a) (hr : ∀ v, 0 ≤ r v) :
    (∀ u v, 0 ≤ M u v) ∧ (∀ u, ∑ v, M u v = b u) ∧
      (∀ v, ∑ u, M u v ≤ r v) ∧
      (∀ S, ∑ u, ∑ v, M u v * |bit S u - bit S v| ≤ ∑ e, |G.cross S e| * |f e|) ∧
      (entries M).card ≤ pending b r f := by
  induction run with
  | @done b r f F zero =>
    refine ⟨by simp,by simp [zero],by simpa using hr,fun S => ?_,by simp [entries,live]⟩
    simpa using (show 0 ≤ ∑ e, |G.cross S e| * |f e| from
      sum_nonneg fun _ _ => by positivity)
  | link _ _ _ _ _ _ _ _ ih => exact ih hr
  | @cancel b r f F M a s t e A g q _ _ _ _ _ _ _ _ _ pay sat _ ih =>
    obtain ⟨pos,row,col,cost,num⟩ := ih hr
    refine ⟨pos,row,col,fun S => ?_,num.trans (Nat.add_le_add_left sat.le _)⟩
    rw [← paid_cut pay]
    exact (cost S).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))
  | @send b r f F M a s t A g q _ _ _ path _ hq _ rl pay sat _ ih =>
    obtain ⟨pos,row,col,cost,num⟩ := ih (debit_nn hr rl)
    have hj : G.net (fun i => q*g i) = pair s t q := by
      rw [net_smul,path.divergence]
      ext v
      simp [pair,mul_sub,mul_ite]
    refine ⟨?_,?_,?_,?_,(entries_augment _ _ _ _).trans (Nat.succ_le_of_lt (num.trans_lt sat))⟩
    · intro u v
      unfold augment
      exact add_nonneg (pos u v) (by split; exacts [hq.le,le_rfl])
    · intro u
      by_cases h : s = u <;> simp [augment,sum_add_distrib,row,debit,h]
    · intro v
      have le := col v
      by_cases h : t = v <;> simp [augment,sum_add_distrib,debit,h] at le ⊢ <;> linarith
    intro S
    have delta : (∑ u, ∑ v, (if s = u ∧ t = v then q else 0) * |bit S u-bit S v|) =
        q * |bit S s-bit S t| := by
      rw [sum_eq_single s]
      · simp [ite_mul]
      · intro u _ ne
        simp [Ne.symm ne]
      simp
    simp only [augment,add_mul,sum_add_distrib,delta]
    apply (add_le_add (cost S) (pay_pair hj hq.le S)).trans
    exact (paid_cut (j := fun i => q*g i) pay S).le

/-- Iterate path queries and bottleneck updates until supply is exhausted.
An invalid input also stops within the same fuel bound. -/
def extract (G : Network V E) (b r : V → ℝ) (f : E → ℝ) : (V → V → ℝ) × ℕ :=
  let z := G.runForest (credit b r f ∅) b r f ∅
  (z.1,z.2.1)

theorem extract_spec (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u) (hr : ∀ v, 0 ≤ r v) :
    let z := G.extract b r f
    G.Extraction b r f ∅ z.1 z.2 ∧ z.2 ≤ credit b r f ∅ := by
  have run := runForest_spec (G.empty_forest f) le hb hr (le_refl _)
  exact ⟨run.1,Extraction.cost run.1 (G.empty_forest f)⟩

open DynamicForest

def extractEvents (G : Network V E) (b r : V → ℝ) (f : E → ℝ) :=
  (G.runForest (credit b r f ∅) b r f ∅).2.2

def pathEdits (G : Network V E) (b r : V → ℝ) (f : E → ℝ) :=
  edits (G.successor f ∅) (fun _ _ => False) (G.extractEvents b r f)

theorem extract_edits {w : ℕ} (size : Fintype.card V < 2^w)
    (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u) (hr : ∀ v, 0 ≤ r v) :
    G.pathEdits b r f ≤ 3*(G.extract b r f).2*(1+3*w) := by
  have run := runForest_spec (G.empty_forest f) le hb hr (le_refl _)
  have init : Preferred (G.successor f ∅) (fun _ _ => False) :=
    ⟨fun _ _ h => h.elim,fun _ _ _ h => h.elim⟩
  have z : DynamicForest.potential (G.successor f ∅) (fun _ _ => False) = 0 := by
    simp [DynamicForest.potential,due,Heavy,successor]
  have bound := run.2.1.edits_le init size
  rw [z,Nat.add_zero] at bound
  exact bound.trans (Nat.mul_le_mul_right _ run.2.2)

omit [DecidableEq V] [Fintype V] in
theorem Bounded.live_subset {k : ℝ} (bd : G.Bounded f k) : live f ⊆ live G.cap := by
  intro e he
  rw [mem_live] at he ⊢
  intro z
  exact he (abs_nonpos_iff.mp (by simpa [z] using bd e))

theorem Extraction.bounded {w : V → ℝ} {k : ℝ} {F : Finset E} {M : V → V → ℝ} {a : ℕ}
    (run : G.Extraction b w f F M a) (bd : G.Bounded f k) (hw : ∀ v, 0 ≤ w v) :
    G.Matching M b w k ∧
      (entries M).card ≤ (live b).card + (live w).card + (live G.cap).card := by
  obtain ⟨pos,row,col,cost,num⟩ := run.spec hw
  refine ⟨⟨pos,row,col,fun S => (cost S).trans ?_⟩,
    num.trans (Nat.add_le_add_left (card_le_card bd.live_subset) _)⟩
  rw [cut,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm k]
    exact mul_le_mul_of_nonneg_left (bd i) (abs_nonneg _)

theorem Bounded.sparse {w : V → ℝ} {k : ℝ}
    (bd : G.Bounded f k) (hb : ∀ v, 0 ≤ b v) (hw : ∀ v, 0 ≤ w v)
    (le : ∀ v, b v - w v ≤ G.net f v) :
    let M := (G.extract b w f).1
    G.Matching M b w k ∧
      (entries M).card ≤ (live b).card + (live w).card + (live G.cap).card := by
  exact (extract_spec le hb hw).1.bounded bd hw

end GraphAlgorithms.Congestion.Network

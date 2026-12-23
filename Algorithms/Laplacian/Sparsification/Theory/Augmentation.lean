import Algorithms.Laplacian.Sparsification.Theory.Center
import Algorithms.Laplacian.Sparsification.Theory.Sampling
import Mathlib.Algebra.BigOperators.Fin

/-!
# Removing the connectivity hypothesis from sampled sparsification

Make vertex zero an anchor and shift all old indices by one. Keep the m
original edges first, then attach one tiny edge to each of the n vertices.
After sampling, zero every record touching the anchor and decrement the
endpoints with saturation. The proof needs that a positive retained edge
comes from a positive original edge. Sampling supplies that fact even for
graphs with isolated vertices, loops and zero conductances.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Augmentation
open MatrixAlgorithms Finset

variable {n m k Y W : ℕ} {ε : ℝ} (G : Graph n m)

def amount (Y : ℕ) : ℝ := G.unitWeight / (8 * Y * (n+1) * (m+1))

theorem amount_pos (hy : 0 < Y) : 0 < amount G Y := by
  have := G.unitWeight_pos
  unfold amount
  positivity

private theorem amount_le (hy : 0 < Y) : amount G Y ≤ G.unitWeight := by
  apply div_le_self G.unitWeight_pos.le
  have y : (1:ℝ) ≤ Y := by exact_mod_cast hy
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) y)
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    (le_add_of_nonneg_left (Nat.cast_nonneg m))

def augment (Y : ℕ) : Graph (n+1) (m+n) where
  src := Fin.append (fun e => (G.src e).succ) (fun _ => 0)
  dst := Fin.append (fun e => (G.dst e).succ) Fin.succ
  weight := Fin.append G.weight (fun _ => amount G Y)
  nonneg e := by
    refine Fin.addCases ?_ ?_ e
    · intro i
      rw [Fin.append_left]
      exact G.nonneg i
    intro i
    rw [Fin.append_right]
    exact div_nonneg G.unitWeight_pos.le (by positivity)

theorem connected (hy : 0 < Y) : (augment G Y).PositiveConnected := by
  let H := augment G Y
  let R := fun x y => ∃ e, H.src e = x ∧ H.dst e = y ∧ 0 < H.weight e
  have link (i : Fin (n+1)) : Relation.EqvGen R 0 i := by
    refine Fin.cases (.refl _) ?_ i
    intro j
    refine .rel _ _ ⟨Fin.natAdd m j,?_,?_,?_⟩
    all_goals simp only [H,augment,Fin.append_right]
    exact amount_pos G hy
  exact fun i j => .trans _ 0 _ (.symm _ _ (link i)) (link j)

theorem unitWeight (hn : 0 < n) (hy : 0 < Y) :
    (augment G Y).unitWeight = amount G Y := by
  have hp : (augment G Y).weight (Fin.natAdd m ⟨0,hn⟩) = amount G Y := by
    simp only [augment,Fin.append_right]
  have pos := amount_pos G hy
  apply le_antisymm
  · exact ((augment G Y).unitWeight_le (hp.symm ▸ pos : 0 < (augment G Y).weight
      (Fin.natAdd m ⟨0,hn⟩))).trans_eq hp
  let l := List.ofFn (augment G Y).weight
  have least := Order.leastNonzero_fold l
  have nz := (least.lower _ (List.mem_ofFn.mpr ⟨_,hp⟩) pos.ne').1
  unfold Graph.unitWeight Order.unitFactor
  rw [ite_eq_right nz]
  obtain ⟨e,eq⟩ := List.mem_ofFn.mp (least.member nz)
  rw [← eq]
  have live : (augment G Y).weight e ≠ 0 := eq.symm ▸ nz
  revert live
  refine Fin.addCases ?_ ?_ e
  · intro j
    simp only [augment,Fin.append_left]
    exact fun ne => (amount_le G hy).trans (G.unitWeight_le ((G.nonneg j).lt_of_ne ne.symm))
  intro j
  simp [augment,Fin.append_right]

theorem spread (hn : 0 < n) (hy : 0 < Y) (hw : 0 < W)
    (bound : ∀ e, G.weight e ≤ W * G.unitWeight) (j : Fin (m+n)) :
    (augment G Y).weight j ≤ (↑(8 * Y * (n+1) * (m+1) * W : ℕ) : ℝ) *
      (augment G Y).unitWeight := by
  rw [unitWeight G hn hy, show (↑(8 * Y * (n+1) * (m+1) * W : ℕ) : ℝ) * amount G Y =
    W * G.unitWeight by push_cast; unfold amount; field_simp]
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [augment,Fin.append_left] using! bound i
  intro i
  simp only [augment,Fin.append_right]
  exact (amount_le G hy).trans (le_mul_of_one_le_left G.unitWeight_pos.le (by exact_mod_cast hw))

/-- The saturating predecessor is defined on the anchor too. -/
def lower (hn : 0 < n) (i : Fin (n+1)) : Fin n := ⟨i.val-1,by omega⟩

@[simp] theorem lower_succ (hn : 0 < n) (i : Fin n) : lower hn i.succ = i := by
  ext
  simp [lower]

def project (hn : 0 < n) (H : Graph (n+1) k) : Graph n k where
  src e := lower hn (H.src e)
  dst e := lower hn (H.dst e)
  weight e := if H.src e = 0 ∨ H.dst e = 0 then 0 else H.weight e
  nonneg e := by split <;> first | exact le_rfl | exact H.nonneg e

private def lift (x : Vec n) : Vec (n+1) := Fin.cons 0 x

private theorem energy (Y : ℕ) (x : Vec n) :
    (augment G Y).energy (lift x) = G.energy x + amount G Y * ∑ i, x i ^ 2 := by
  rw [energy_eq,energy_eq,Fin.sum_univ_add,mul_sum]
  simp only [augment, Fin.append_left, Fin.append_right, lift, Fin.cons_zero,
    Fin.cons_succ, zero_sub, neg_sq]

private theorem cut (Y : ℕ) :
    (augment G Y).energy (lift (fun _ => 1)) = amount G Y * n := by
  rw [energy]
  simp [energy_eq]

private theorem edge (hn : 0 < n) (a b : Fin (n+1)) (w : ℝ) (hw : 0 ≤ w)
    {x : Vec n} {D : ℝ} (bound : ∀ i, x i ^ 2 ≤ D) :
    let v := (if a = 0 ∨ b = 0 then 0 else w) * (x (lower hn a) - x (lower hn b))^2
    let u := w * (lift x a - lift x b)^2
    let q := lift (fun _ : Fin n => 1)
    v ≤ u ∧ u ≤ v + D * (w * (q a - q b)^2) := by
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [lift,Fin.succ_ne_zero, mul_comm D w]
  all_goals exact ⟨mul_nonneg hw (sq_nonneg _),mul_le_mul_of_nonneg_left (bound _) hw⟩

/-- The artificial weight of any graph H is exactly the energy of
the anchor cut. This controls the loss from erasing anchor edges. -/
private theorem erase (hn : 0 < n) (H : Graph (n+1) k)
    {x : Vec n} {D : ℝ} (bound : ∀ i, x i ^ 2 ≤ D) :
    (project hn H).energy x ≤ H.energy (lift x) ∧
      H.energy (lift x) ≤ (project hn H).energy x + D * H.energy (lift (fun _ => 1)) := by
  rw [energy_eq,energy_eq,energy_eq,mul_sum,← sum_add_distrib]
  exact ⟨sum_le_sum fun j _ => (edge hn _ _ _ (H.nonneg j) bound).1,
    sum_le_sum fun j _ => (edge hn _ _ _ (H.nonneg j) bound).2⟩

/-- Positive output edges use oriented pairs from the positive support
of the original graph. Zero-weight records have no such obligation. -/
def Supported (H : Graph n k) := ∀ j, 0 < H.weight j →
  ∃ e, 0 < G.weight e ∧ H.src j = G.src e ∧ H.dst j = G.dst e

theorem sample_supported (hn : 0 < n) (Y : ℕ)
    (p : Vec (m+n)) (nn : ∀ e, 0 ≤ p e) (w : Fin k → Fin (m+n)) :
    Supported G (project hn (sample (augment G Y) p nn w)) := by
  intro j
  simp only [project, sample]
  have split (a : Fin (m+n)) : (∃ e, a = Fin.castAdd n e) ∨ ∃ i, a = Fin.natAdd m i :=
    Fin.addCases (motive := fun a => (∃ e, a = Fin.castAdd n e) ∨ ∃ i, a = Fin.natAdd m i)
      (fun e => .inl ⟨e,rfl⟩) (fun i => .inr ⟨i,rfl⟩) a
  rcases split (w j) with ⟨e,eq⟩|⟨i,eq⟩
  · simp only [eq,augment,Fin.append_left,Fin.succ_ne_zero,or_self,ite_false,lower_succ]
    intro pos
    refine ⟨e,?_,rfl,rfl⟩
    rcases (G.nonneg e).eq_or_lt with z|h
    · simp [← z] at pos
    exact h
  simp only [eq,augment,Fin.append_right,true_or,ite_true,lt_self_iff_false,false_implies]

private theorem preserved {x y : Vec n}
    (same : ∀ e, 0 < G.weight e → y (G.src e) - y (G.dst e) = x (G.src e) - x (G.dst e)) :
    G.energy y = G.energy x := by
  rw [energy_eq,energy_eq]
  refine sum_congr rfl fun e _ => ?_
  rcases (G.nonneg e).eq_or_lt with z|h
  · simp [← z]
  rw [same e h]

/-- Bound the price of the added edges in units of the original energy. -/
private theorem overhead (he : 0 < ε) (inv : 1/ε ≤ Y) (x : Vec n) :
    amount G Y * n * (m * G.energy x / G.unitWeight) ≤ ε/8 * G.energy x := by
  have u := G.unitWeight_pos
  have hy := (one_div_pos.mpr he).trans_le inv
  have one := (div_le_iff₀ he).mp inv
  have E := G.energy_nonneg x
  rw [show amount G Y * n * (m * G.energy x / G.unitWeight) =
      ((n:ℝ)*m / ((n+1)*(m+1))) * (1 / Y) / 8 * G.energy x by
    unfold amount; field_simp]
  apply mul_le_mul_of_nonneg_right _ E
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ ((div_le_iff₀ hy).mpr (show 1 ≤ ε * Y by rwa [mul_comm]))
  apply mul_le_of_le_one_left (by positivity)
  rw [div_le_iff₀ (by positivity),one_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

variable {G} {H : Graph (n+1) k} {cap : ℕ}

/-- The projected graph has the desired accuracy provided positive
retained edges respect the original support. Without that condition,
a tiny edge between components could violate the kernel constraint. -/
theorem project_of_supported (hn : 0 < n) (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y)
    (support : Supported G (project hn H))
    (ok : (augment G Y).Sparsifies H cap (ε/2)) :
    G.Sparsifies (project hn H) cap ε := by
  refine ⟨ok.1, fun x => ?_⟩
  obtain ⟨y,same,bound⟩ := Center.bounded G x
  have proj : (project hn H).energy y = (project hn H).energy x := by
    apply preserved
    intro j live
    obtain ⟨e,pos,src,dst⟩ := support j live
    rw [src,dst]
    exact same e pos
  rw [← proj]
  let D := m * G.energy x / G.unitWeight
  have E := G.energy_nonneg x
  have u := G.unitWeight_pos
  have hy : 0 < Y := by exact_mod_cast (one_div_pos.mpr he).trans_le inv
  have d : 0 ≤ D := by unfold D; positivity
  have pos := amount_pos G hy
  have allowance : 2 * (amount G Y * n * D) ≤ ε/4 * G.energy x := by
    unfold D
    linarith only [overhead G he inv x]
  have first : amount G Y * ∑ i, y i ^ 2 ≤ amount G Y * n * D := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ pos.le
    simpa [D] using sum_le_sum (s := univ) (fun i _ => bound i)
  have add : 0 ≤ amount G Y * ∑ i, y i ^ 2 := by positivity
  have second : D * H.energy (lift (fun _ => 1)) ≤ 2 * (amount G Y * n * D) := by
    have c := (ok.2 (lift (fun _ => 1))).2
    rw [cut] at c
    rw [mul_comm D,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (c.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) d
  have main := ok.2 (lift y)
  rw [energy,preserved G same] at main
  obtain ⟨down,up⟩ := erase hn H bound
  have slack := mul_nonneg he.le E
  have a := mul_nonneg (show 0 ≤ 1-ε/2 by linarith) add
  have b := mul_le_mul_of_nonneg_right (show 1+ε/2 ≤ 2 by linarith) add
  constructor
  · linarith only [main.1,a,slack,up,second,allowance]
  linarith only [main.2,b,slack,down,first,allowance]

/-- Connected sampling at half tolerance is sufficient for every input
with a vertex. The number of output records is unchanged. -/
theorem project_sample (hn : 0 < n) (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y)
    {p : Vec (m+n)} {nn : ∀ e, 0 ≤ p e} {w : Fin k → Fin (m+n)}
    (ok : (augment G Y).Sparsifies (sample (augment G Y) p nn w) cap (ε/2)) :
    G.Sparsifies (project hn (sample (augment G Y) p nn w)) cap ε :=
  project_of_supported hn he small inv (sample_supported G hn Y p nn w) ok

end GraphAlgorithms.Graph.Sparsification.Augmentation

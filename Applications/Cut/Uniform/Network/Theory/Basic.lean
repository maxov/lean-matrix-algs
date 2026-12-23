/-
  Construct the stopped-walk kernel on a connected positive-weight graph.
  Unit diagonal plus the Laplacian is solved against one indicator per
  column, then the maximum principle and connectivity give strict positivity.
  This is a finite existence proof. A fast implementation only solves against
  the required right-hand sides and need never materialize the matrix.
-/
import Applications.Cut.Uniform.Network.Theory.Rates
import Applications.Cut.Uniform.Network.Theory.Voltages
import Applications.Cut.Uniform.Routing.Theory.Slow

namespace UniformCut.Network
open Std Lean.Grind CutCertificate Energy Voltages
variable {R V E : Type}

/-- A predicate constant across every edge is constant on the vertex set. -/
def Connected (es : List E) (src dst : E → V) : Prop :=
  ∀ p : V → Prop, (∀ e, e ∈ es → (p (src e) ↔ p (dst e))) →
    ∀ i, p i → ∀ j, p j

variable [Field R] [DecidableEq V]

/-- Test Green's identity against a single vertex indicator. This converts
    a row of the adjacency-based Laplacian to an oriented edge divergence. -/
theorem adj_gradient (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (f : V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (i : V) :
    total vs (fun j => Ground.adj es src dst w i j * (f i - f j)) =
    Current.divergence es src dst (gradient src dst w f) i := by
  let L := Rates.lap vs (Ground.adj es src dst w) f
  have weak := Ground.green vs es src dst w f (fun j => Ground.delta j i) nd allV
  have left : total vs (fun j => L j * Ground.delta j i) = L i := by
    have eq : (fun j => L j * Ground.delta j i) = fun j => Ground.delta j i * L j := by
      funext j
      exact CommRing.mul_comm _ _
    rw [eq, Ground.eval_delta vs i L nd allV]
  unfold L Rates.lap at left
  rw [left] at weak
  rw [weak]
  unfold Current.divergence gradient Ground.delta
  apply congrArg (total es)
  funext e
  grind

/-- The first-event equations give the exact solve required by the sweep.
    No assumption about the endpoints being distinct is needed here. -/
theorem solves (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (mix : Resolvent es src dst w P) :
    Slow.Solves vs es src dst w (applyP vs P) := by
  intro x i
  rw [adj_gradient vs es src dst w (applyP vs P x) nd allV,
      resolvent_gradient vs es src dst w P x nd allV mix]
  grind

/-- Equivalence of the row and adjacency descriptions, column by column. -/
theorem column_iff (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) :
    Resolvent es src dst w P ↔
    ∀ i v, P i v + Rates.lap vs (Ground.adj es src dst w) (fun j => P j v) i = stop i v := by
  have lap (i v : V) :
      Rates.lap vs (Ground.adj es src dst w) (fun j => P j v) i =
      P i v * total es (rowWeight src dst w i) -
        total es (fun e => rowWeight src dst w i e * P (other src dst i e) v) := by
    unfold Rates.lap
    rw [adj_gradient vs es src dst w (fun j => P j v) nd allV, divergence_gradient]
  constructor
  · intro mix i v
    have := mix i v
    rw [lap]
    grind
  · intro columns i v
    have eq := columns i v
    rw [lap] at eq
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem adj_nonneg (es : List E) (src dst : E → V) (w : E → R)
    (hw : ∀ e, 0 ≤ w e) : ∀ i j, 0 ≤ Ground.adj es src dst w i j := by
  intro i j
  apply CutCertificate.total_nonneg
  intro e
  apply OrderedRing.mul_nonneg (hw e)
  unfold Ground.delta
  split <;> split <;> split <;> split <;> grind

theorem kernel_nonneg (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (mix : Resolvent es src dst w P) :
    ∀ i v, 0 ≤ P i v := by
  have columns := (column_iff vs es src dst w P nd allV).mp mix
  intro i v
  refine Rates.solve_nonneg vs (Ground.adj es src dst w) (fun _ => 1)
    (fun j => P j v) allV (adj_nonneg es src dst w hw)
    (fun _ => OrderedRing.zero_lt_one) ?_ i
  intro j
  rw [Semiring.one_mul, columns j v]
  exact stop_nonneg j v

/-- The row sums solve the same system as the constant one vector. -/
theorem kernel_unit (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (mix : Resolvent es src dst w P) :
    ∀ i, total vs (P i) = 1 := by
  let one := fun _ : V => (1:R)
  have solution : applyP vs P one = one := by
    refine Rates.solve_unique vs (Ground.adj es src dst w) one (applyP vs P one) one allV
      (adj_nonneg es src dst w hw) (fun _ => OrderedRing.zero_lt_one) ?_
    intro i
    have h := solves vs es src dst w P nd allV mix one i
    unfold one at h ⊢
    rw [Rates.lap_const, Semiring.one_mul, Semiring.one_mul, Semiring.add_zero]
    exact h.symm
  intro i
  have h := congrFun solution i
  simpa only [applyP, one, Semiring.mul_one] using h

/-- Every summand on the right of the row equation is nonnegative. -/
private theorem row_terms (src dst : E → V) (w : E → R) (P : V → V → R)
    (hw : ∀ e, 0 < w e) (hp : ∀ i v, 0 ≤ P i v) (i v : V) (e : E) :
    0 ≤ rowWeight src dst w i e * P (other src dst i e) v := by
  apply OrderedRing.mul_nonneg _ (hp _ _)
  have he := hw e
  unfold rowWeight
  split
  · grind
  · split <;> grind

/-- A zero entry forces the same column to vanish across each edge. -/
private theorem propagate (es : List E) (src dst : E → V) (w : E → R) (P : V → V → R)
    (hw : ∀ e, 0 < w e) (hp : ∀ i v, 0 ≤ P i v) (mix : Resolvent es src dst w P)
    (v i : V) (hi : P i v = 0) (e : E) (mem : e ∈ es)
    (incident : rowWeight src dst w i e = w e) :
    P (other src dst i e) v = 0 := by
  have ub := CutCertificate.term_le_total es _ (row_terms src dst w P hw hp i v) e mem
  rw [incident] at ub
  have eq := mix i v
  rw [hi, Semiring.mul_zero] at eq
  have stop0 : 0 ≤ (stop i v : R) := stop_nonneg i v
  have nn := hp (other src dst i e) v
  by_cases z : P (other src dst i e) v = 0
  · exact z
  · have := OrderedRing.mul_pos (hw e) (show 0 < P (other src dst i e) v by grind)
    grind

theorem kernel_positive (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hw : ∀ e, 0 < w e) (conn : Connected es src dst) (mix : Resolvent es src dst w P) :
    ∀ i v, 0 < P i v := by
  have hp := kernel_nonneg vs es src dst w P nd allV (fun e => Preorder.le_of_lt (hw e)) mix
  intro i v
  have step : ∀ e, e ∈ es → (P (src e) v = 0 ↔ P (dst e) v = 0) := by
    intro e mem
    constructor
    · intro h
      have hi := propagate es src dst w P hw hp mix v (src e) h e mem
        (by unfold rowWeight; rw [ite_eq_left rfl])
      simpa only [other, ite_true] using hi
    · intro h
      by_cases self : src e = dst e
      · rw [self]; exact h
      · have hi := propagate es src dst w P hw hp mix v (dst e) h e mem
          (by unfold rowWeight; rw [ite_eq_right self, ite_eq_left rfl])
        simpa only [other, ite_eq_right self, ite_true] using hi
  by_cases h : P i v = 0
  · have diag : P v v = 0 := conn (fun j => P j v = 0) step i h v
    have eq := mix v v
    rw [diag, Semiring.mul_zero, stop, ite_eq_left rfl] at eq
    have nn := CutCertificate.total_nonneg es _ (row_terms src dst w P hw hp v v)
    grind
  · have := hp i v
    grind

/-- Solve (I+L)P = I columnwise. Nonnegative weights already suffice
    for existence. Strict positivity of every entry uses connectivity. -/
theorem kernel (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hw : ∀ e, 0 ≤ w e) :
    ∃ P : V → V → R, Resolvent es src dst w P := by
  have sol (v : V) := Rates.solve vs (Ground.adj es src dst w) (fun _ => 1)
    (fun i => stop i v) allV nd (adj_nonneg es src dst w hw) (fun _ => OrderedRing.zero_lt_one)
  let P := fun i v => Classical.choose (sol v) i
  refine ⟨P, (column_iff vs es src dst w P nd allV).mpr ?_⟩
  intro i v
  have eq := Classical.choose_spec (sol v) i
  rw [Semiring.one_mul] at eq
  exact eq

theorem exists_resolvent (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hw : ∀ e, 0 < w e) (conn : Connected es src dst) :
    ∃ P : V → V → R, Resolvent es src dst w P ∧
      (∀ i v, 0 < P i v) ∧ ∀ i, total vs (P i) = 1 := by
  have nn := fun e => Preorder.le_of_lt (hw e)
  obtain ⟨P, mix⟩ := kernel vs es src dst w nd allV nn
  exact ⟨P, mix, kernel_positive vs es src dst w P nd allV hw conn mix,
    kernel_unit vs es src dst w P nd allV nn mix⟩

/-- The solve has a unique kernel, irrespective of connectivity. -/
theorem unique (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P Q : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (hp : Resolvent es src dst w P) (hq : Resolvent es src dst w Q) :
    P = Q := by
  have p := (column_iff vs es src dst w P nd allV).mp hp
  have q := (column_iff vs es src dst w Q nd allV).mp hq
  funext i v
  have same : (fun j => P j v) = (fun j => Q j v) := by
    refine Rates.solve_unique vs (Ground.adj es src dst w) (fun _ => 1)
      (fun j => P j v) (fun j => Q j v) allV (adj_nonneg es src dst w hw)
      (fun _ => OrderedRing.zero_lt_one) ?_
    intro j
    rw [Semiring.one_mul, Semiring.one_mul, p j v, q j v]
  exact congrFun same i

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Green's identity against another column gives symmetry of the kernel. -/
theorem symmetric (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (mix : Resolvent es src dst w P) (i v : V) : P i v = P v i := by
  have col := (column_iff vs es src dst w P nd allV).mp mix
  have pairing (a b : V) :
      P a b = total vs (fun j => P j a * P j b) +
      total es (fun e => w e * (P (src e) a - P (dst e) a) * (P (src e) b - P (dst e) b)) := by
    have eq (j : V) : Ground.delta j a * P j b =
        P j a * P j b + Rates.lap vs (Ground.adj es src dst w) (fun t => P t a) j * P j b := by
      have h : P j a + Rates.lap vs (Ground.adj es src dst w) (fun t => P t a) j =
          Ground.delta j a := col j a
      rw [← h, Semiring.right_distrib]
    have summed := congrArg (total vs) (funext eq)
    rw [Ground.eval_delta vs a (fun j => P j b) nd allV, total_add] at summed
    unfold Rates.lap at summed
    rw [Ground.green vs es src dst w (fun j => P j a) (fun j => P j b) nd allV] at summed
    exact summed
  rw [pairing i v, pairing v i]
  congr 1
  · apply congrArg (total vs)
    funext j
    exact CommRing.mul_comm _ _
  · apply congrArg (total es)
    funext e
    grind

/-- Positive definiteness in the quadratic-form convention. The hypothesis
    exhibits one nonzero coordinate of the input. -/
theorem positive_definite (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (mix : Resolvent es src dst w P)
    (x : V → R) (nonzero : ∃ i, x i ≠ 0) :
    0 < total vs (fun i => x i * applyP vs P x i) := by
  have solved := solves vs es src dst w P nd allV mix
  let f := applyP vs P x
  have ne : ∃ i, f i ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have z : f = (fun _ => 0) := by
      funext j
      apply Classical.byContradiction
      exact fun h => no ⟨j,h⟩
    obtain ⟨i, hi⟩ := nonzero
    have h : x i = f i + Rates.lap vs (Ground.adj es src dst w) f i := solved x i
    rw [z, Rates.lap_const, Semiring.add_zero] at h
    exact hi h
  obtain ⟨j, hj⟩ := ne
  have sq (y : R) : 0 ≤ y * y := by rw [← Semiring.pow_two]; exact OrderedRing.sq_nonneg
  have gt : 0 < f j * f j := by rw [← Semiring.pow_two]; exact OrderedRing.sq_pos hj
  have positive := Preorder.lt_of_lt_of_le gt
    (CutCertificate.term_le_total vs (fun i => f i * f i) (fun i => sq (f i)) j (allV j))
  have edge (e : E) :
      0 ≤ w e * (f (src e) - f (dst e)) * (f (src e) - f (dst e)) := by
    rw [Semiring.mul_assoc]
    exact OrderedRing.mul_nonneg (hw e) (sq _)
  have nn := CutCertificate.total_nonneg es _ edge
  change 0 < total vs (fun i => x i * f i)
  rw [Slow.test vs es src dst w (applyP vs P) nd allV solved x f]
  unfold f at *
  grind

end UniformCut.Network

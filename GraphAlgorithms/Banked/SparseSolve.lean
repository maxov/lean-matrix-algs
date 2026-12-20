import GraphAlgorithms.Banked.FactorPass

/-! Sparse iterative refinement for diag(d) + L. Header cell 2 contains
the requested number p of binary digits. The diagonal, RHS, answer and
residual occupy real banks 4, 5, 6 and 7 respectively. -/
namespace MatrixAlgorithms.SparseFactor
open RealRAM
noncomputable section
open Matrix
variable {n m : ℕ} {G : Graph n m} {F : Factor n} {d b x : Vec n} {s t : Memory}

structure Input (G : Graph n m) (d b : Vec n) (s : Memory) : Prop where
  graph : G.Stored s
  diag : Holds 4 d s
  rhs : Holds 5 b s

theorem Input.keep {a : BankId} (h : Input G d b s) (f : ScalarFrame a s t) (ha : a = 6 ∨ a = 7 ∨ a = 1) :
    Input G d b t := by
  rcases ha with rfl | rfl | rfl <;>
    exact ⟨h.graph.keep f (by decide), f.keep (by decide) h.diag, f.keep (by decide) h.rhs⟩

def state (G : Graph n m) (d b : Vec n) (F : Factor n) (x : Vec n) : Assertion :=
  fun s => Input G d b s ∧ Stored F s ∧ Holds 6 x s

def diff : ScalarExpr 1 true := ScalarExpr.sub (.add (.mul (.load 4 idx) (.load 6 idx)) (.load 7 idx)) (.load 5 idx)
def residual := Graph.applyLap 6 7 ;; tabulate (header 0) 7 diff

theorem residual_spec (h : Input G d b s) (hx : Holds 6 x s) :
    Hoare residual (· = s) (fun t => ScalarFrame 7 s t ∧ Holds 7 (system G d *ᵥ x - b) t)
      (Graph.lapTime n m + (3 + n*15)) := by
  apply (Graph.lap_spec (out := 7) h.graph (by decide) (by decide) hx).bind
  rintro u ⟨f,lap⟩
  have hu := h.keep f (by decide)
  apply (tabulate_spec emptyEnv u (header 0) 7 diff (system G d *ᵥ x - b) hu.graph.vertices ?_).post
  · exact fun _ ht => ⟨f.trans ht.1, ht.2⟩
  intro i t g same
  change t.scalar 4 i * t.scalar 6 i + t.scalar 7 i - t.scalar 5 i = _
  rw [same, lap i, (f.trans g).keep (by decide) h.diag i, (f.trans g).keep (by decide) hx i,
    (f.trans g).keep (by decide) h.rhs i, system, add_mulVec, Pi.sub_apply, Pi.add_apply,
    mulVec_diagonal]

def body := residual ;; correction ;; zipVec .sub 6 7 6
def stepTime (n m q : ℕ) :=
  (Graph.lapTime n m + (3 + n*15)) + (correctionTime n q + (3 + n*10))

theorem body_spec (G : Graph n m) (d b x : Vec n) (F : Factor n) :
    Hoare body (state G d b F x) (state G d b F (step F (system G d) b x))
      (stepTime n m F.ops.length) := by
  apply liftHoare
  rintro s ⟨h,hF,hx⟩
  apply (residual_spec h hx).bind
  rintro t ⟨f,r⟩
  apply (correction_spec (hF.keep f (by decide) (by decide))
    (h.keep f (by decide)).graph.vertices r).bind
  rintro u ⟨g,z⟩
  have hu := h.keep (f.trans g) (by decide)
  apply (sub_spec u 6 7 6 _ _ hu.graph.vertices ((f.trans g).keep (by decide) hx) z).post
  rintro v ⟨k,y⟩
  exact ⟨hu.keep k (by decide),
    (hF.keep (f.trans g) (by decide) (by decide)).keep k (by decide) (by decide), y⟩

def program : Extended 0 := zeros (header 0) 6 ;; Code.times (.mul (.lit 4) (header 2)) body

def time (n m q p : ℕ) := 8 + 5*n + 4*p*(26 + 40*n + 40*m + 50*q)

theorem program_spec (G : Graph n m) (d b : Vec n) (F : Factor n) (p : ℕ) :
    Hoare program (fun s => Input G d b s ∧ Stored F s ∧ s.nat 0 2 = p)
      (state G d b F (iterate F (system G d) b (4*p))) (time n m F.ops.length p) := by
  apply liftHoare
  rintro s ⟨h,hF,hp⟩
  rw [show time n m F.ops.length p =
    (3 + n*5) + (5 + 4*p*(stepTime n m F.ops.length + 2)) by
      unfold time stepTime correctionTime Graph.lapTime
      ring]
  apply (zeros_spec s (header 0) 6 h.graph.vertices).bind
  rintro t ⟨f,y⟩
  apply Hoare.times _ (4*p)
    (fun i => state G d b F (iterate F (system G d) b i)) (stepTime n m F.ops.length)
  · rintro u rfl
    refine ⟨?_,h.keep f (by decide), hF.keep f (by decide) (by decide), y⟩
    change 4 * u.nat 0 2 = _
    rw [f.nat,hp]
  intro i _
  exact body_spec _ _ _ _ _

/-- Setup for the standalone solver. The pivot is d + 2 degree.
The empty edit list is explicitly written even for dirty scratch space. -/
def pivotExpr : ScalarExpr 1 true := ScalarExpr.add (.load 4 idx) (.add (.load 1 idx) (.load 1 idx))
def prepare := Graph.degrees 1 ;; tabulate (header 0) 1 pivotExpr ;; Code.storeNat 0 (.lit 3) (.lit 0)
def setupTime (n m : ℕ) := 15 + 17*n + 22*m

theorem prepare_spec (G : Graph n m) (d b : Vec n) (pos : ∀ i, 0 < d i) (p : ℕ) :
    Hoare prepare (fun s => Input G d b s ∧ s.nat 0 2 = p)
      (fun t => Input G d b t ∧ Stored (localFactor G d pos) t ∧ t.nat 0 2 = p)
      (setupTime n m) := by
  rw [show setupTime n m = ((3 + n*5) + ((3 + m*11) + (3 + m*11))) +
    ((3 + n*12) + 3) by unfold setupTime; omega]
  apply liftHoare
  rintro s ⟨h,hp⟩
  apply (Graph.degrees_spec (out := 1) h.graph (by decide)).bind
  rintro t ⟨f,deg⟩
  have ht := h.keep f (by decide)
  apply (tabulate_spec emptyEnv t (header 0) 1 pivotExpr (localFactor G d pos).pivot
    ht.graph.vertices ?_).bind
  · rintro u ⟨g,piv⟩ v rfl
    have hv := ht.keep g (by decide)
    refine ⟨?_, le_rfl⟩
    change Input G d b (v.writeNat 0 3 0) ∧ Stored _ (v.writeNat 0 3 0) ∧
      (v.writeNat 0 3 0).nat 0 2 = p
    refine ⟨⟨⟨?_,?_,?_,?_,hv.graph.weight⟩,hv.diag,hv.rhs⟩,⟨?_,?_,?_,?_,piv⟩,?_⟩ <;>
      simp [Memory.writeNat, localFactor, g.nat, f.nat, hp, h.graph.vertices, h.graph.edges,
        h.graph.src, h.graph.dst]
  intro i v g same
  change v.scalar 4 i + (v.scalar 1 i + v.scalar 1 i) = _
  rw [same, deg i, g.keep (by decide) ht.diag i]
  rfl

def standalone := prepare ;; program

theorem standalone_spec (G : Graph n m) (d b : Vec n) (pos : ∀ i, 0 < d i) (p : ℕ) :
    Hoare standalone (fun s => Input G d b s ∧ s.nat 0 2 = p)
      (state G d b (localFactor G d pos) (iterate (localFactor G d pos) (system G d) b (4*p)))
      (setupTime n m + time n m 0 p) :=
  (prepare_spec G d b pos p).seq (program_spec G d b (localFactor G d pos) p)

theorem growth {α : Type} (L : Filter α) (n m q p : α → ℕ) :
    Asymptotics.IsBigO L (fun a => ((setupTime (n a) (m a) + time (n a) (m a) (q a) (p a) : ℕ) : ℝ))
      (fun a => (((p a + 1) * (n a + m a + q a + 1) : ℕ) : ℝ)) := by
  apply bigO_of_le L 200
  intro a
  unfold setupTime time
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]
  ring_nf
  omega

end
end MatrixAlgorithms.SparseFactor

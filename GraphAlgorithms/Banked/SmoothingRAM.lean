import GraphAlgorithms.Banked.Examples
import MatrixAlgorithms.Banked.Extrema

/-! Uniform gradient descent for graph smoothing. The program computes
the step size from the graph once, without any input certificate. -/
namespace RealRAM.Smoothing
open Matrix
noncomputable section
variable {n m : ℕ} (G : Graph n m)

/-- Maximum weighted degree, with value zero on the empty vertex set. -/
def maxDegree := sSup (Set.range G.degree)

def bound := 1 + (maxDegree G + maxDegree G)

/-- The direction is the gradient of half the objective. -/
def step (x : Vec n) (B : ℝ) (y : Vec n) :=
  y - B⁻¹ • (y + G.lap *ᵥ y - x)

def iterate (x : Vec n) (B : ℝ) : ℕ → Vec n
  | 0 => 0
  | k+1 => step G x B (iterate x B k)

/-- The maximum kernel needs a nonempty input. Pay for a branch and
write zero in the empty case. -/
def peak : Extended 0 :=
  .branch (.lt (.lit 0) (header 0)) (extremum .max 3 4) (.store 4 (.lit 0) .zero)

theorem peak_spec (s : Memory) (hn : s.nat 0 0 = n) (hd : Holds 3 G.degree s) :
    Hoare peak (· = s) (fun t => ScalarFrame 4 s t ∧ t.scalar 4 0 = maxDegree G)
      (5 + (4 + (3 + n*10))) := by
  rw [← max_self (4 + (3 + n*10))]
  apply Hoare.branch (a := 4 + (3 + n*10)) (b := 4 + (3 + n*10))
  · rintro t ⟨ht, pos⟩
    subst t
    change decide (0 < s.nat 0 0) = true at pos
    rw [hn] at pos
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨⟨f, h⟩, time⟩ := maximum_spec s 3 4 G.degree hn (by decide) hd s rfl
      exact ⟨⟨f, h.csSup_eq.symm⟩, time⟩
  · rintro t ⟨ht, empty⟩
    subst t
    change decide (0 < s.nat 0 0) = false at empty
    simp [hn] at empty
    clear hn
    subst n
    refine ⟨⟨(ScalarFrame.refl 4 s).write 0 0, ?_⟩, ?_⟩
    · change (s.write 4 0 0).scalar 4 0 = maxDegree G
      simp [maxDegree]
    · exact le_of_lt (show 3 < 4 + (3 + 0*10) by decide)

/-- Reuse the cell that held the maximum degree. -/
def reciprocal : Extended 0 := .store 4 (.lit 0)
  (.div .one (.add .one (.add (.load 4 (.lit 0)) (.load 4 (.lit 0)))))

theorem reciprocal_spec (s : Memory) (h : s.scalar 4 0 = maxDegree G) :
    Hoare reciprocal (· = s) (fun t => ScalarFrame 4 s t ∧ t.scalar 4 0 = (bound G)⁻¹) 11 := by
  rintro t ht
  subst t
  let r := 1 / (1 + (s.scalar 4 0 + s.scalar 4 0))
  refine ⟨⟨(ScalarFrame.refl 4 s).write 0 r, ?_⟩, le_rfl⟩
  change (s.write 4 0 r).scalar 4 0 = (bound G)⁻¹
  simp [r, h, bound]

/-- Bank 1 holds the data, bank 2 the iterate, bank 3 the temporary
Laplacian product (reusing the degree buffer), and cell (4,0) the step size.
Fuse the pointwise arithmetic into one in-place pass. -/
def update : ScalarExpr 1 true :=
  .sub (.load 2 idx) (.mul (.load 4 (.lit 0))
    (.sub (.add (.load 2 idx) (.load 3 idx)) (.load 1 idx)))

def body := Graph.applyLap 2 3 ;; tabulate (header 0) 2 update

def invariant (x y : Vec n) (B : ℝ) : Assertion :=
  fun s => G.Stored s ∧ Holds 1 x s ∧ Holds 2 y s ∧ s.scalar 4 0 = B⁻¹

def stepTime (n m : ℕ) := Graph.lapTime n m + (3 + n*18)

theorem body_spec (x y : Vec n) (B : ℝ) :
    Hoare body (invariant G x y B) (invariant G x (step G x B y) B) (stepTime n m) := by
  apply liftHoare
  rintro s ⟨g, hx, hy, hB⟩
  apply (Graph.lap_spec (out := 3) g (by decide) (by decide) hy).bind
  rintro u ⟨hu, lap⟩
  have gu := g.keep hu (by decide)
  have xu := hu.keep (by decide) hx
  have yu := hu.keep (by decide) hy
  have bu : u.scalar 4 0 = B⁻¹ := by rw [hu.scalar 4 (by decide), hB]
  apply (tabulate_spec emptyEnv u (header 0) 2 update (step G x B y) gu.vertices ?_).post
  · rintro t ⟨ht, value⟩
    exact ⟨gu.keep ht (by decide), ht.keep (by decide) xu, value,
      by rw [ht.scalar 4 (by decide), bu]⟩
  intro i t f same
  change t.scalar 2 i - t.scalar 4 0 * (t.scalar 2 i + t.scalar 3 i - t.scalar 1 i) = _
  rw [same, yu i, f.scalar 4 (by decide), bu, f.keep (by decide) lap i, f.keep (by decide) xu i]
  rfl

def program :=
  Graph.degrees 3 ;; peak ;; reciprocal ;; zeros (header 0) 2 ;; Code.times (header 2) body

def time (n m k : ℕ) :=
  ((3 + n*5) + ((3 + m*11) + (3 + m*11))) +
    ((5 + (4 + (3 + n*10))) + (11 + ((3 + n*5) + (3 + k * (stepTime n m + 2)))))

theorem program_spec (x : Vec n) (k : ℕ) :
    Hoare program (fun s => G.Stored s ∧ Holds 1 x s ∧ s.nat 0 2 = k)
      (invariant G x (iterate G x (bound G) k) (bound G)) (time n m k) := by
  apply liftHoare
  rintro s ⟨g, hx, hk⟩
  apply (Graph.degrees_spec (out := 3) g (by decide)).bind
  rintro u ⟨fu, hu⟩
  have gu := g.keep fu (by decide)
  apply (peak_spec G u gu.vertices hu).bind
  rintro v ⟨fv, hv⟩
  apply (reciprocal_spec G v hv).bind
  rintro w ⟨fw, hw⟩
  have f := fv.trans fw
  have gw := gu.keep f (by decide)
  have xw := f.keep (by decide) (fu.keep (by decide) hx)
  apply (zeros_spec w (header 0) 2 gw.vertices).bind
  rintro t ⟨ft, ht⟩
  apply Hoare.times (header 2) k
    (fun i => invariant G x (iterate G x (bound G) i) (bound G)) (stepTime n m)
  · rintro a ha
    subst a
    exact ⟨show t.nat 0 2 = k by rw [ft.nat, f.nat, fu.nat, hk],
      gw.keep ft (by decide), ft.keep (by decide) xw, ht, by rw [ft.scalar 4 (by decide), hw]⟩
  intro i _
  rw [iterate]
  exact body_spec G x _ _

theorem time_eq (n m k : ℕ) :
    time n m k = (38 + 20*n + 22*m) + k * (14 + 23*n + 40*m) := by
  unfold time stepTime Graph.lapTime
  ring

def output (a : SystemInput) : Packed :=
  ⟨a.n, iterate a.graph a.b (bound a.graph) a.k⟩

def algorithm : Algorithm SystemInput.layout (vectorLayout 2) (GraphOf output)
    (fun a => time a.n a.m a.k) program.writes true := by
  apply Algorithm.ofHoare
  intro a
  exact (program_spec a.graph a.b a.k).post fun _ h => ⟨h.1.vertices, h.2.2.1⟩

theorem computes : ComputableWithin SystemInput.layout (vectorLayout 2) (GraphOf output)
    (fun a => time a.n a.m a.k) true := algorithm.computable

theorem linear (L : Filter SystemInput) :
    ComputableInO SystemInput.layout (vectorLayout 2) (GraphOf output) L
      (fun a => (a.k+1) * (a.n+a.m+1)) true := by
  apply computes.bigO L _ 40
  intro a
  rw [time_eq]
  have h : 14 + 23*a.n + 40*a.m ≤ 40 * (a.n+a.m+1) := by omega
  have hk := Nat.mul_le_mul_left a.k h
  rw [← mul_assoc, mul_comm a.k 40, mul_assoc] at hk
  rw [Nat.succ_mul a.k, mul_add 40 (a.k * _)]
  omega

end
end RealRAM.Smoothing

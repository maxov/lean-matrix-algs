import RealRAM.VectorAdd
import RealRAM.Dot
import RealRAM.Refinement
import RealRAM.Layouts
import RealRAM.Automation

namespace RealRAM
noncomputable section

namespace PairInput
open VectorAdd

theorem add_time : ComputableWithin inputs outputs (GraphOf sum) budget := computable

theorem dot_time : ComputableWithin inputs (scalarLayout 3) (GraphOf Dot.dot)
    (fun a => Dot.budget a.n) :=
  (Dot.algorithm 1 2 3 (by decide) (by decide) (by decide)).computable

theorem dot_not_free : ¬ ComputableWithin inputs (scalarLayout 3) (GraphOf Dot.dot) (fun _ => 0) := by
  rintro ⟨_, ⟨p⟩⟩
  let a : PairInput := ⟨0, 0, 0⟩
  let s : Memory := ⟨fun _ _ => 0, fun _ _ => 1⟩
  obtain ⟨⟨_, _, rfl, out⟩, time⟩ := p.correct a s ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [zeroSteps _ _ _ (Nat.eq_zero_of_le_zero time)] at out
  change (1 : ℝ) = dotProduct (0 : Vec 0) (0 : Vec 0) at out
  simp at out

theorem add_linear (L : Filter PairInput) :
    ComputableInO inputs outputs (GraphOf sum) L (fun a => a.n + 1) := linear L

theorem dot_linear (L : Filter PairInput) :
    ComputableInO inputs (scalarLayout 3) (GraphOf Dot.dot) L (fun a => a.n + 1) :=
  dot_time.bigO L _ 12 (fun a => by unfold Dot.budget; omega)

theorem squared_sum :
    ComputableWithin inputs (scalarLayout 4) (GraphOf fun a => dotProduct (a.x + a.y) (a.x + a.y))
      (fun a => budget a + Dot.budget a.n) := (Dot.square.comp algorithm).computable

end PairInput

structure SystemInput where
  n : ℕ
  m : ℕ
  graph : Graph n m
  b : Vec n
  k : ℕ

namespace SystemInput
def cells : Rep SystemInput := fun a s =>
  a.graph.Stored s ∧ Holds 1 a.b s ∧ s.nat 0 2 = a.k

theorem total (a : SystemInput) : ∃ s, cells a s := by
  let heads := fun i : ℕ => if i = 0 then a.n else if i = 1 then a.m else a.k
  let src := pad (fun i => (a.graph.src i).val)
  let dst := pad (fun i => (a.graph.dst i).val)
  let s : Memory := ⟨fun b => if b = 0 then heads else if b = 1 then src else dst,
    fun b => if b = 0 then pad a.graph.weight else pad a.b⟩
  refine ⟨s, ⟨rfl, rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i => ?_, rfl⟩ <;>
    simp [s, src, dst]

def layout : Layout SystemInput where
  holds := cells
  total := total
  unique := by
    rintro ⟨n,m,G,b,k⟩ ⟨n',m',H,c,l⟩ s ⟨g,hb,hk⟩ ⟨h,hc,hl⟩
    have en : n = n' := g.vertices.symm.trans h.vertices
    have em : m = m' := g.edges.symm.trans h.edges
    have ek : k = l := hk.symm.trans hl
    subst n' m' l
    rw [show G = H from g.unique h, Holds.unique b c s hb hc]

def lapProduct (a : SystemInput) : Packed := ⟨a.n, a.graph.lap.mulVec a.b⟩

def lapAlgorithm : Algorithm layout (vectorLayout 2) (GraphOf lapProduct)
    (fun a => Graph.lapTime a.n a.m) (Graph.applyLap 1 2).writes true := by
  apply Algorithm.ofHoare
  intro a
  apply liftHoare
  rintro s ⟨g, b, _⟩
  exact (Graph.lap_spec (out := 2) g (by decide) (by decide) b).post fun t ht =>
    ⟨show t.nat 0 0 = a.n by rw [ht.1.nat, g.vertices], ht.2⟩

theorem lap_time : ComputableWithin layout (vectorLayout 2) (GraphOf lapProduct)
    (fun a => Graph.lapTime a.n a.m) true := lapAlgorithm.computable

theorem lap_linear (L : Filter SystemInput) :
    ComputableInO layout (vectorLayout 2) (GraphOf lapProduct) L (fun a => a.m + a.n + 1) true :=
  lap_time.bigO L _ 40 (fun a => by unfold Graph.lapTime; omega)

open Matrix

/-- The encoding contains b, never the witness z of consistency. -/
def supported (S : Solver) := layout.restrict
  (fun a => S.supports a.graph ∧ ∃ z, a.graph.lap *ᵥ z = a.b)

def solution (a : SystemInput) (y : Packed) :=
  ∃ z x : Vec a.n, a.graph.lap *ᵥ z = a.b ∧ y = ⟨a.n,x⟩ ∧
    a.graph.seminorm (x-z) ≤ (1/2 : ℝ)^a.k * a.graph.seminorm z

def solveAlgorithm (S : Solver) : Algorithm (supported S) (vectorLayout 2)
    (fun a => solution a.val) (fun a => S.totalTime a.val.graph a.val.k) S.program.writes true where
  program := S.program
  correct := by
    rintro ⟨a,ok,z,hz⟩ s ⟨g,hb,hk⟩
    change Holds 1 a.b s at hb
    rw [← hz] at hb
    obtain ⟨ht,tm⟩ := S.program_spec a.graph ok z a.k s ⟨g,hb,hk⟩
    exact ⟨⟨S.program.frame _ _, ⟨a.n, S.approx a.graph (a.graph.lap *ᵥ z) a.k⟩,
      ⟨z, _, hz, rfl, S.error a.graph ok z a.k⟩, ht.1.vertices, ht.2.2.1⟩, tm⟩

theorem solve_time (S : Solver) : ComputableWithin (supported S) (vectorLayout 2)
    (fun a => solution a.val) (fun a => S.totalTime a.val.graph a.val.k) true :=
  (solveAlgorithm S).computable

/-- Uniform in n, m, k and the solver budget. Nonempty instances absorb
the constant loop overhead. Setup and initialization live in totalTime. -/
theorem iterations_O (S : Solver) (L : Filter SystemInput)
    (nonempty : ∀ᶠ a in L, 0 < a.n) :
    Asymptotics.IsBigO L (fun a => ((a.k * (S.stepTime a.graph + 2) : ℕ) : ℝ))
      (fun a => ((a.k * (S.queryTime a.graph + a.m + a.n) : ℕ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (64 : ℝ)
  filter_upwards [nonempty] with a ha
  simp only [Real.norm_natCast]
  have h : S.stepTime a.graph + 2 ≤ 64 * (S.queryTime a.graph + a.m + a.n) := by
    unfold Solver.stepTime Graph.lapTime
    omega
  have hk := Nat.mul_le_mul_left a.k h
  rw [← mul_assoc, mul_comm a.k 64, mul_assoc] at hk
  exact_mod_cast hk

end SystemInput

/-- An end-to-end composition using a vector sum, an edge-list product
and the ordinary inner product. The same bank 3 is used twice. -/
theorem energy_of_sum {n m : ℕ} (G : Graph n m) (x y : Vec n) :
    Hoare (zipVec .add 1 2 3 ;; Graph.applyLap 3 4 ;; inner 3 4 5)
      (fun s => G.Stored s ∧ Holds 1 x s ∧ Holds 2 y s)
      (fun t => t.scalar 5 0 = G.energy (x+y))
      ((3 + n*10) + (Graph.lapTime n m + (3 + (3 + n*12)))) := by
  apply liftHoare
  rintro s ⟨g, hx, hy⟩
  apply (add_spec s 1 2 3 x y g.vertices hx hy).bind
  rintro t ⟨f, sum⟩
  have gt := g.keep f (by decide)
  apply (Graph.lap_spec (out := 4) gt (by decide) (by decide) sum).bind
  rintro u ⟨h, prod⟩
  have gu := gt.keep h (by decide)
  exact (inner_spec u 3 4 5 _ _ (by decide) (by decide) gu.vertices
    (h.keep (by decide) sum) prod).post fun _ res => res.2

end
end RealRAM

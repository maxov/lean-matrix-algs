import RealRAM.Layouts
import GraphAlgorithms.Banked.Refinement

namespace RealRAM
noncomputable section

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

end
end RealRAM

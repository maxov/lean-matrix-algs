import RealRAM.Refinement
import RealRAM.Layouts
import RealRAM.Automation

namespace RealRAM
noncomputable section

structure PairInput where
  n : ℕ
  x : Vec n
  y : Vec n

namespace PairInput

def layout : Rep PairInput :=
  fun a s => s.nat 0 0 = a.n ∧ Holds 1 a.x s ∧ Holds 2 a.y s

theorem total (a : PairInput) : ∃ s, layout a s := by
  refine ⟨⟨fun _ _ => a.n, fun b => if b = 1 then pad a.x else pad a.y⟩,
    rfl, fun i => ?_, fun i => ?_⟩ <;> simp

def sum (a : PairInput) : Packed := ⟨a.n, a.x + a.y⟩
def dot (a : PairInput) := dotProduct a.x a.y

theorem add_time : ComputableInTime layout (vectorRep 3) sum (fun a => 3 + a.n * 10) := by
  refine computable_iff.mpr ⟨total, vector_unique 3, zipVec .add 1 2 3, ?_⟩
  intro a
  apply liftTriple
  rintro s ⟨hn, hx, hy⟩
  exact (add_spec s 1 2 3 _ _ hn hx hy).post fun t ht =>
    ⟨show t.nat 0 0 = a.n by rw [ht.1.nat, hn], ht.2⟩

def scalar : Rep ℝ := fun x s => s.real 3 0 = x

theorem dot_time : ComputableInTime layout scalar dot (fun a => 3 + (3 + a.n * 12)) := by
  refine computable_iff.mpr ⟨total, fun _ _ _ hx hy => hx.symm.trans hy, inner 1 2 3, ?_⟩
  intro a
  apply liftTriple
  rintro s ⟨hn, hx, hy⟩
  exact (inner_spec s 1 2 3 _ _ (by decide) (by decide) hn hx hy).post fun _ ht => ht.2

/-- A free return cannot implement the inner product in this layout:
even on an empty input, the uninitialized scalar need not be zero. -/
theorem dot_not_free : ¬ ComputableInTime layout scalar dot (fun _ => 0) := by
  intro h
  obtain ⟨_, _, p, hp⟩ := computable_iff.mp h
  let a : PairInput := ⟨0, 0, 0⟩
  let s : Mem := ⟨fun _ _ => 0, fun _ _ => 1⟩
  obtain ⟨out, time⟩ := hp a s ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [p.unchanged_of_free [] s (Nat.eq_zero_of_le_zero time)] at out
  change (1 : ℝ) = dotProduct (0 : Vec 0) (0 : Vec 0) at out
  simp at out

theorem add_linear (L : Filter PairInput) :
    ComputableInO layout (vectorRep 3) sum L (fun a => a.n + 1) :=
  add_time.bigO L _ 10 (fun a => by omega)

theorem dot_linear (L : Filter PairInput) :
    ComputableInO layout scalar dot L (fun a => a.n + 1) :=
  dot_time.bigO L _ 12 (fun a => by omega)

/-- An ordinary composition proof. Reuse the result of addition twice
without physically duplicating the vector. -/
theorem squared_sum :
    ComputableInTime layout (fun x s => s.real 4 0 = x) (fun a => dotProduct (a.x + a.y) (a.x + a.y))
      (fun a => (3 + a.n * 10) + (3 + (3 + a.n * 12))) := by
  have square : ComputableInTime (vectorRep 3) (fun x s => s.real 4 0 = x)
      (fun v => dotProduct v.x v.x) (fun v => 3 + (3 + v.n * 12)) := by
    refine computable_iff.mpr ⟨?_, fun _ _ _ hx hy => hx.symm.trans hy, inner 3 3 4, ?_⟩
    · intro v
      exact ⟨⟨fun _ _ => v.n, fun _ => pad v.x⟩, rfl, pad_val v.x⟩
    intro v
    apply liftTriple
    rintro s ⟨hn, hx⟩
    exact (inner_spec s 3 3 4 _ _ (by decide) (by decide) hn hx hx).post fun _ ht => ht.2
  exact square.comp add_time

end PairInput

structure SystemInput where
  n : ℕ
  m : ℕ
  graph : Graph n m
  b : Vec n
  k : ℕ

namespace SystemInput
def layout : Rep SystemInput := fun a s =>
  a.graph.Stored s ∧ Holds 1 a.b s ∧ s.nat 0 2 = a.k

theorem total (a : SystemInput) : ∃ s, layout a s := by
  let heads := fun i : ℕ => if i = 0 then a.n else if i = 1 then a.m else a.k
  let src := pad (fun i => (a.graph.src i).val)
  let dst := pad (fun i => (a.graph.dst i).val)
  let s : Mem := ⟨fun b => if b = 0 then heads else if b = 1 then src else dst,
    fun b => if b = 0 then pad a.graph.weight else pad a.b⟩
  refine ⟨s, ⟨rfl, rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i => ?_, rfl⟩ <;>
    simp [s, src, dst]

def lapProduct (a : SystemInput) : Packed := ⟨a.n, a.graph.lap.mulVec a.b⟩

theorem lap_time : ComputableInTime layout (vectorRep 2) lapProduct
    (fun a => Graph.lapTime a.n a.m) := by
  refine computable_iff.mpr ⟨total, vector_unique 2, Graph.applyLap 1 2, ?_⟩
  intro a
  apply liftTriple
  rintro s ⟨g, b, _⟩
  exact (Graph.lap_spec (out := 2) g (by decide) (by decide) b).post fun t ht =>
    ⟨show t.nat 0 0 = a.n by rw [ht.1.nat, g.vertices], ht.2⟩

theorem lap_linear (L : Filter SystemInput) :
    ComputableInO layout (vectorRep 2) lapProduct L (fun a => a.m + a.n + 1) :=
  lap_time.bigO L _ 40 (fun a => by unfold Graph.lapTime; omega)

open Matrix

/-- The encoding contains b, never the witness z of consistency. -/
theorem solve_time (S : Solver) : SolvableInTime layout (vectorRep 2)
    (fun a => S.supports a.graph ∧ ∃ z, a.graph.lap *ᵥ z = a.b)
    (fun a y => ∃ z x : Vec a.n, a.graph.lap *ᵥ z = a.b ∧ y = ⟨a.n,x⟩ ∧
      a.graph.seminorm (x-z) ≤ (1/2 : ℝ)^a.k * a.graph.seminorm z)
    (fun a => S.totalTime a.graph a.k) := by
  refine ⟨fun a _ => total a, vector_unique 2, S.program, ?_⟩
  rintro a ⟨ok, z, hz⟩
  unfold layout
  rw [← hz]
  apply (S.program_spec a.graph ok z a.k).post
  intro t ht
  exact ⟨⟨a.n, S.approx a.graph (a.graph.lap *ᵥ z) a.k⟩,
    ⟨z, _, hz, rfl, S.error a.graph ok z a.k⟩, ht.1.vertices, ht.2.2.1⟩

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
    Triple (zipVec .add 1 2 3 ;; Graph.applyLap 3 4 ;; inner 3 4 5)
      (fun s => G.Stored s ∧ Holds 1 x s ∧ Holds 2 y s)
      (fun t => t.real 5 0 = G.energy (x+y))
      ((3 + n*10) + (Graph.lapTime n m + (3 + (3 + n*12)))) := by
  apply liftTriple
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

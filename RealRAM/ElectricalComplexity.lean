import RealRAM.ElectricalDense
import RealRAM.ElectricalWalk
import RealRAM.Layouts

/-! Uniform computation of the voltages, currents and total escape mass
from a weighted edge list and a cut indicator. -/
namespace RealRAM.Electrical
open Matrix Filter Topology
noncomputable section

/-- The output scalar is the limiting escape mass of the finite-horizon process. -/
theorem Measured.escape_limit {n m : ℕ} {D : ShiftedSolver} {G : Graph n m}
    {S : Finset (Fin n)} {t : Mem} (h : Measured D G S t) :
    Tendsto (fun k => ∑ i ∈ S, ∑ j ∈ Sᶜ, stopped G k i j) atTop (𝓝 (t.real 8 0)) := by
  rw [h.escape_prob]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => endpoint_law G i j

structure Instance where
  n : ℕ
  m : ℕ
  graph : Graph n m
  side : Finset (Fin n)

def layout : Rep Instance := fun a s =>
  a.graph.Stored s ∧ Holds 5 (Cut.indicator a.side) s

theorem total (a : Instance) : ∃ s, layout a s := by
  let src := pad (fun i => (a.graph.src i).val)
  let dst := pad (fun i => (a.graph.dst i).val)
  let s : Mem := ⟨fun b => if b = 0 then (fun i => if i = 0 then a.n else a.m)
      else if b = 1 then src else dst,
    fun b => if b = 0 then pad a.graph.weight else pad (Cut.indicator a.side)⟩
  refine ⟨s, ⟨rfl, rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i => ?_⟩ <;>
    simp [s, src, dst]

structure Answer where
  n : ℕ
  m : ℕ
  voltage : Vec n
  flow : Vec m
  mass : ℝ

def answer (a : Instance) : Answer :=
  ⟨a.n, a.m, P a.graph *ᵥ Cut.indicator a.side, current a.graph a.side,
    ∑ i ∈ a.side, ∑ j ∈ a.sideᶜ, P a.graph i j⟩

def output : Rep Answer := fun z t =>
  t.nat 0 0 = z.n ∧ t.nat 0 1 = z.m ∧ Holds 6 z.voltage t ∧
    Holds 7 z.flow t ∧ t.real 8 0 = z.mass

theorem output_unique : Unambiguous output := by
  rintro ⟨n,m,x,j,v⟩ ⟨n',m',x',j',v'⟩ s ⟨hn, hm, hx, hj, hv⟩ ⟨kn, km, kx, kj, kv⟩
  have en : n = n' := hn.symm.trans kn
  have em : m = m' := hm.symm.trans km
  subst n' m'
  have ex := Holds.unique x x' s hx kx
  have ej := Holds.unique j j' s hj kj
  have ev : v = v' := hv.symm.trans kv
  rw [ex, ej, ev]

theorem computes (D : ShiftedSolver) : ComputableInTime layout output answer
    (fun a => D.setupCost a.n a.m + responseCost D a.n a.m) := by
  refine computable_iff.mpr ⟨total, output_unique, program D, ?_⟩
  intro a
  exact (program_spec D a.graph a.side).post fun _ h =>
    ⟨h.graph.vertices, h.graph.edges, h.voltage, h.flow, h.escape_prob⟩

theorem solver_bound (D : ShiftedSolver) (L : Filter Instance) :
    ComputableInO layout output answer L
      (fun a => D.setupCost a.n a.m + D.callCost a.n a.m + a.n + a.m + 1) := by
  apply (computes D).bigO L _ 15
  intro a
  rw [response_cost]
  omega

theorem dense_bound (L : Filter Instance) :
    ComputableInO layout output answer L (fun a => a.n^3 + a.m + 1) := by
  apply (computes dense).bigO L _ 187
  intro a
  rw [dense_setup_cost, dense_response_cost]
  have h₂ : a.n ≤ a.n^2 := Nat.le_self_pow (by decide) _
  have h₃ : a.n^2 ≤ a.n^3 := by
    cases h : a.n with
    | zero => decide
    | succ n => exact Nat.pow_le_pow_right (by omega) (by decide)
  omega

end
end RealRAM.Electrical

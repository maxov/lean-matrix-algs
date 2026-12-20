import GraphAlgorithms.Banked.IncidenceRound

/-! Refine the finite elimination process by a single counted RAM loop.
The potential counts both live and stale records of eligible vertices. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n M q : ℕ} {V D : Finset (Fin (n+1))} {a : Store (n+1)}
  {s : Memory} {w : Supply (n+1) M} {H : Bag (n+1)} {v : Fin q → Fin (n+1)}

theorem step_size {N : ℕ} {b : Store N} (le : b.edges.length ≤ M)
    (k : Fin N) (t : Tape (degree b.edges k)) : (b.step k t).edges.length ≤ M := by
  simpa [Store.step,size] using le

/-- The final mathematical store determined by the very same array of tickets. -/
def follow (w : Supply (n+1) M) : {q : ℕ} → (Fin q → Fin (n+1)) → q ≤ n+1 →
    (a : Store (n+1)) → a.edges.length ≤ M → Store (n+1)
  | 0, _, _, a, _ => a
  | _+1, v, hq, a, le =>
    let i := slot w hq
    let k := v i
    let t := pairs w k le
    follow w (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step k t) (step_size le k t)

def credit {N : ℕ} (a : Store N) := a.batchBudget + 245 * a.draws
def loopTime {N : ℕ} (q : ℕ) (z : Store N) := poolBudget q + 55*q + credit z

theorem pay_step {k : Fin (n+1)} (hk : k ∈ V) (t : Tape (degree a.edges k))
    {x y : ℕ} {z : Store (n+1)}
    (first : x ≤ price (q+1) (degree H k) (degree a.edges k))
    (rest : y + credit (a.step k t) ≤
      42 * potential (H ++ batch a.edges k t) (V.erase k) + loopTime q z) :
    x + 2 + y + credit a ≤ 42 * potential H V + loopTime (q+1) z := by
  have p := pay H k hk (batch a.edges k t)
  rw [show (batch a.edges k t).length = degree a.edges k from List.length_ofFn] at p
  have sum : poolBudget (q+1) = poolBudget q + poolFee (q+1) := sum_range_succ _ _
  simp only [price,loopTime,credit,Store.step,sum] at first rest ⊢
  omega

/-- A closed body does not read the hidden loop index. Peel off the
first iteration, keeping the machine's two steps of loop overhead. -/
theorem front (f : Memory → Result Memory) (s : Memory) (q : ℕ) :
    let r := iterations (fun _ => f) s (q+1)
    let t := iterations (fun _ => f) (f s).value q
    r.value = t.value ∧ r.usage.steps = (f s).usage.steps + 2 + t.usage.steps := by
  induction q with
  | zero => simp [iterations,Usage.append]
  | succ q ih =>
    obtain ⟨eq,tm⟩ := ih
    simp only [iterations,Usage.append] at eq tm ⊢
    rw [eq,tm,add_assoc]
    exact ⟨rfl,rfl⟩

def repeatBody := iterations (fun _ => RealRAM.run body emptyEnv)
def loop := Code.times Pool.count body

theorem repeated (hq : q ≤ n+1) (le : a.edges.length ≤ M) (h : State w V v a D H s) :
    let z := follow w v hq a le
    let r := repeatBody s q
    Path V a z ∧ Packed ∅ z r.value ∧ Header s r.value ∧
      r.usage.steps + credit a ≤ 42 * potential H V + loopTime q z := by
  induction q generalizing V a D H s with
  | zero =>
    have empty : V = ∅ := by ext k; simp [h.pool.mem]
    rw [empty] at h ⊢
    refine ⟨.stop a,h.packed,fun _ _ => rfl,?_⟩
    simp [repeatBody,iterations,loopTime,poolBudget,follow]
  | succ q ih =>
    let i := slot w hq
    let k := v i
    let t := pairs w k le
    have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
    obtain ⟨next,hdr,tm⟩ := body_spec hq le h
    obtain ⟨path,out,head,tail⟩ := ih (Nat.le_of_succ_le hq) (step_size le k t) next
    have eq := front (RealRAM.run body emptyEnv) s q
    simp only [follow,repeatBody,eq.1,eq.2]
    exact ⟨.step hk t path,out,fun j hj => (head j hj).trans (hdr j hj),pay_step hk t tm tail⟩

theorem loop_spec (hq : q ≤ n+1) (le : a.edges.length ≤ M) (h : State w V v a D H s) :
    let z := follow w v hq a le
    let r := RealRAM.run loop emptyEnv s
    Path V a z ∧ Packed ∅ z r.value ∧ Header s r.value ∧
      r.usage.steps ≤ 3 + 42 * potential H V + loopTime q z := by
  obtain ⟨path,out,hdr,tm⟩ := repeated hq le h
  change Path _ _ _ ∧ Packed _ _ (repeatBody s (s.nat 20 0)).value ∧ Header s (repeatBody s (s.nat 20 0)).value ∧
    3 + (repeatBody s (s.nat 20 0)).usage.steps ≤ _
  rw [h.pool.size]
  exact ⟨path,out,hdr,by omega⟩

end
end GraphAlgorithms.Elim.Incidence

import RealRAM.ElectricalMatrix
import RealRAM.Inverse

/-! Concrete exact solver. Materialize I + L, invert once, then use a
dense matrix-vector product per call. The graph and RHS survive setup. -/
namespace RealRAM.Electrical
open Dense Matrix
noncomputable section
variable {n m : ℕ} (G : Graph n m) (x : Vec n)

namespace Direct

/-- The dense inverse consists of loops, sequences, and writes to real
scratch banks. It leaves natural memory and all edge rates untouched. -/
private def scratch : Cmd → Prop
  | .store a _ _ => 0 ≠ a
  | .loop _ p => scratch p
  | .seq p q => scratch p ∧ scratch q
  | _ => False

private def kept (s t : Mem) := t.nat = s.nat ∧ t.real 0 = s.real 0

private theorem scratch_keeps (p : Cmd) (h : scratch p) (e : Env) (s : Mem) :
    kept s (p.run e s).1 := by
  induction p generalizing e s with
  | store a i x =>
    change 0 ≠ a at h
    exact ⟨rfl, Function.update_of_ne h _ _⟩
  | seq p q ip iq =>
    obtain ⟨hp, hq⟩ := (show scratch p ∧ scratch q from h)
    obtain ⟨a,b⟩ := ip hp e s
    obtain ⟨c,d⟩ := iq hq e (p.run e s).1
    exact ⟨c.trans a, d.trans b⟩
  | loop count body ih =>
    let f := fun i => body.run (i :: e)
    suffices ∀ k, kept s (steps f s k).1 from this (count.eval e s)
    intro k
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k prior =>
      obtain ⟨a,b⟩ := ih h (k :: e) (steps f s k).1
      exact ⟨a.trans prior.1, b.trans prior.2⟩
  | _ => simp [scratch] at h

private theorem inverse_keeps (s : Mem) : kept s (inverse.run [] s).1 := by
  apply scratch_keeps
  simp [inverse, Dense.trans, stage, getColumn, rowSum, applyRows, copyBack,
    zeros, tabulate, scatter, scratch]

/-- Save m in natural bank 3, switch to the square matrix layout for the
inverse kernel, then restore the edge count before any graph operations. -/
def invert : Cmd :=
  .storeNat 3 (.lit 0) (header 1) ;;
  .storeNat 0 (.lit 1) (header 0) ;;
  inverse ;;
  .storeNat 0 (.lit 1) (.load 3 (.lit 0))

def ready := Holds 2 (flat (P G))

theorem invert_spec {s : Mem} (g : G.Stored s) (rhs : Holds 5 x s)
    (matrix : Holds 1 (flat (1 + G.lap)) s) :
    Triple invert (· = s) (fun t => G.Stored t ∧ Holds 5 x t ∧ ready G t)
      (4 + (4 + (invTime n + 4))) := by
  intro t ht
  subst t
  let u := (s.writeNat 3 0 (s.nat 0 1)).writeNat 0 1 (s.nat 0 0)
  have input : Input (1 + G.lap) x u := by
    exact ⟨by simp [u, Mem.writeNat, g.vertices], by simp [u, Mem.writeNat, g.vertices],
      matrix, rhs⟩
  let v := (inverse.run [] u).1
  obtain ⟨⟨iv, mat⟩, time⟩ := inverse_spec (shift_unit G) x u input
  have kn : v.nat = u.nat := (inverse_keeps u).1
  have kr : v.real 0 = s.real 0 := (inverse_keeps u).2
  refine ⟨?_, Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right time 4) 4) 4⟩
  change G.Stored (v.writeNat 0 1 (v.nat 3 0)) ∧ _
  refine ⟨?_, iv.rhs, mat⟩
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp [Mem.writeNat, kn, u, g.vertices]
  · simp [Mem.writeNat, kn, u, g.edges]
  · simp [Mem.writeNat, kn, u, g.src i]
  · simp [Mem.writeNat, kn, u, g.dst i]
  · change v.real 0 i = _
    rw [kr, g.weight i]

def setup := Assembly.build ;; invert
def setupCost (n m : ℕ) := Assembly.cost n m + (4 + (4 + (invTime n + 4)))

theorem setup_spec :
    Triple setup (fun s => G.Stored s ∧ Holds 5 x s)
      (fun t => G.Stored t ∧ Holds 5 x t ∧ ready G t) (setupCost n m) := by
  apply liftTriple
  rintro s ⟨g,rhs⟩
  apply (Assembly.build_spec G g).bind
  rintro t ⟨f, mat⟩
  exact invert_spec G x (g.keep f (by decide)) (f.keep (by decide) rhs) mat

def product := Expr.mul (.load 2 idx) (.load 5 (.rem idx (header 0)))
def call := rowSum (header 0) (header 0) 6 product
def callCost (n _m : ℕ) := rowTime (header 0) (header 0) n n product

theorem call_spec :
    Triple call (fun s => G.Stored s ∧ Holds 5 x s ∧ ready G s)
      (fun t => G.Stored t ∧ Holds 5 x t ∧ ready G t ∧
        ∃ y, Holds 6 y t ∧ (1 + G.lap) *ᵥ y = x) (callCost n m) := by
  apply liftTriple
  rintro s ⟨g, hx, hP⟩
  apply (row_spec [] s (header 0) (header 0) 6 product (fun i j => P G i j * x j) ?_ ?_).post
  · rintro t ⟨f, h⟩
    exact ⟨g.keep f (by decide), f.keep (by decide) hx, f.keep (by decide) hP, _, h, solve G x⟩
  · intro t f
    have hn := (g.keep f (by decide)).vertices
    exact ⟨hn, hn, fun _ => hn⟩
  intro l t f
  change t.real 2 l * t.real 5 (l.val % t.nat 0 0) = _
  rw [f.nat, g.vertices, f.keep (by decide) hP l]
  exact congrArg (flat (P G) l * ·) (f.keep (by decide) hx l.modNat)

end Direct

def dense : ShiftedSolver where
  setup := Direct.setup
  call := Direct.call
  setupCost := Direct.setupCost
  callCost := Direct.callCost
  ready := Direct.ready
  stable r f a := by
    rcases a with rfl | rfl | rfl <;> exact f.keep (by decide) r
  setup_spec := Direct.setup_spec
  call_spec := Direct.call_spec

theorem dense_setup_cost (n m : ℕ) :
    dense.setupCost n m = 39 + 23*n + 48*n^2 + 75*n^3 + 96*m := by
  change Direct.setupCost n m = _
  unfold Direct.setupCost Assembly.cost
  rw [inv_polynomial]
  ring

theorem dense_response_cost (n m : ℕ) :
    responseCost dense n m = 18 + 20*n + 21*n^2 + 14*m := by
  rw [response_cost]
  change (3 + n*5 + (6 + n*n*21)) + 14*m + 15*n + 9 = _
  ring

theorem dense_spec (S : Finset (Fin n)) :
    Triple (program dense) (fun s => G.Stored s ∧ Holds 5 (Cut.indicator S) s)
      (Measured dense G S) (57 + 43*n + 69*n^2 + 75*n^3 + 110*m) := by
  have h := program_spec dense G S
  rw [dense_setup_cost, dense_response_cost] at h
  exact h.mono (le_of_eq (by ring))

end
end RealRAM.Electrical

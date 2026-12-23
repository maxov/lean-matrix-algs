module
public import Algorithms.Machine.Parameters.Template
public import Algorithms.Machine.Randomness.Online.Simulation.CPU

/-! A fixed register bank for the original machine followed by the
runtime parameters and a disjoint pool of temporary registers. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Registers
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → CPU r}
open Online

structure Linked (E : Context α p) (x : α) (le : r ≤ q) (u : State r) (v : State q) : Prop where
  data : view (initial le) v = u
  args : Loaded E x r v

namespace Linked
variable {x : α} {le : r ≤ q} {u : State r} {v t : State q}

theorem keep (h : Linked E x le u v) (k : Keeps (r+p) v t) : Linked E x le u t := by
  refine ⟨Eq.trans ?_ h.data,h.args.keep k le_rfl⟩
  have e : t.regs ∘ (initial le) = v.regs ∘ (initial le) :=
    funext fun i => k.reg _ (show i.val < r+p by omega)
  unfold Registers.view
  rw [e,k.mem]

theorem set (h : Linked E x le u v) (i : Fin r) (a : Cell) :
    Linked E x le (u.set i a) (v.set (initial le i) a) := by
  refine ⟨?_,?_⟩
  · have eq := Registers.set (initial le) v u i a
    rw [← h.data,merge_view] at eq
    rw [eq,view_merge,h.data]
  · intro j l e
    have ne : l ≠ initial le i := fun eq => by
      have hval : l.val = i.val := congrArg Fin.val eq
      omega
    simp only [Data.set,Function.update_of_ne ne]
    exact h.args j l e

theorem tests (E : Context α p) (x : α) (le : r ≤ q) (s : Source) (f : Cond real r) :
    Flat.Tests s (Linked E x le) f (test (initial le) f) := by
  intro u v h
  have eq := test_eval (M := real) (k := s.width) (initial le) f v u
  rwa [← h.data,merge_view,h.data] at eq

theorem op (E : Context α p) (x : α) (le : r ≤ q) (s : Source) (o : Op real r)
    {D : ℕ} (ok : 1 ≤ D) :
    Flat.Sim s (Linked E x le) (.cpu (.op o)) (.cpu (.op (Registers.op (initial le) o))) D 0 := by
  apply Flat.Sim.op
  intro u v h t run
  rw [← h.data] at run
  obtain ⟨z,ex,eq,frame⟩ := invoke le run
  exact ⟨z,⟨1,ok,ex⟩,eq,fun i j e => (frame j (by omega)).trans (h.args i j e)⟩
end Linked

def Compiles (E : Context α p) (a : α → CPU r) (k : ℕ) :=
  ∀ q, ∀ room : r+p+k < q, ∃ c : CPU q, ∀ x (s : Source), width (E.size x) k ≤ s.width →
    Flat.Sim s (Linked E x (show r ≤ q by omega)) (.cpu (a x)) (.cpu c) (time (E.size x) k) 0

theorem Compiles.mono {i j : ℕ} (h : Compiles E a i) (le : i ≤ j) : Compiles E a j := by
  intro q room
  obtain ⟨c,hc⟩ := h q (by omega)
  exact ⟨c,fun x s wide => (hc x s ((width_mono le).trans wide)).mono (time_mono le) le_rfl⟩

end RAMLib.Parameters

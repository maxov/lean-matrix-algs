module
public import Algorithms.Machine.Parameters.Compile

/-! Uniform online programs. Code and register count are fixed before
the inputs are supplied. Both initialization and the slowdown per step
are bounded by a fixed power of the bit length. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers Online
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → Flat.Block r}

def Builds (E : Context α p) (a : α → Flat.Block r) (k : ℕ) :=
  ∀ q, ∀ room : r+p+k < q, ∃ c : Flat.Block q, ∀ x (s : Source), width (E.size x) k ≤ s.width →
    Flat.Sim s (Linked E x (show r ≤ q by omega)) (a x) c (time (E.size x) k) (time (E.size x) k)

def Uniform (E : Context α p) (a : α → Flat.Block r) := ∃ k, Builds E a k

theorem Builds.mono {i j : ℕ} (h : Builds E a i) (le : i ≤ j) : Builds E a j := by
  intro q room
  obtain ⟨c,hc⟩ := h q (by omega)
  exact ⟨c,fun x s wide => (hc x s ((width_mono le).trans wide)).mono (time_mono le) (time_mono le)⟩

namespace Uniform
theorem cpu {c : α → CPU r} (a : Template E c) : Uniform E (fun x => .cpu (c x)) := by
  obtain ⟨k,hk⟩ := a.compile
  refine ⟨k,fun q room => ?_⟩
  obtain ⟨c,hc⟩ := hk q room
  exact ⟨.cpu c,fun x s w => (hc x s w).mono le_rfl (Nat.zero_le _)⟩

theorem draw (i : Fin r) : Uniform E (fun _ => .draw i) := by
  refine ⟨0,fun q room => ?_⟩
  have le : r ≤ q := by omega
  exact ⟨.draw (initial le i),fun x s _ =>
    (Flat.Sim.draw (D := time (E.size x) 0) (s := s) (R := Linked E x le) (k := i)
      (fun _ _ h n => h.set i (.inl n))).mono le_rfl (Nat.zero_le _)⟩

theorem seq (left : Uniform E a) (right : Uniform E b) :
    Uniform E (fun x => .seq (a x) (b x)) := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  let k := max i j
  refine ⟨k+1,fun q room => ?_⟩
  obtain ⟨c,hc⟩ := hi.mono (le_max_left ..) q (show r+p+k < q by omega)
  obtain ⟨d,hd⟩ := hj.mono (le_max_right ..) q (show r+p+k < q by omega)
  refine ⟨.seq c d,fun x s wide => ?_⟩
  have w := (width_mono (Nat.le_succ k)).trans wide
  exact ((hc x s w).seq (hd x s w)).mono (time_mono (Nat.le_succ _))
    (time_add (Nat.lt_succ_self _) (Nat.lt_succ_self _))

theorem branch (t : Cond real r) (left : Uniform E a) (right : Uniform E b) :
    Uniform E (fun x => .branch t (a x) (b x)) := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  refine ⟨max i j,fun q room => ?_⟩
  obtain ⟨c,hc⟩ := hi.mono (le_max_left ..) q room
  obtain ⟨d,hd⟩ := hj.mono (le_max_right ..) q room
  exact ⟨.branch (test (initial (by omega : r ≤ q)) t) c d,fun x s w =>
    .branch (Linked.tests E x _ s t) (hc x s w) (hd x s w)⟩

theorem loop (t : Cond real r) (body : Uniform E a) :
    Uniform E (fun x => .loop t (a x)) := by
  obtain ⟨i,hi⟩ := body
  refine ⟨i+2,fun q room => ?_⟩
  obtain ⟨c,hc⟩ := hi q (by omega)
  refine ⟨.loop (test (initial (by omega : r ≤ q)) t) c,fun x s w => ?_⟩
  have sim := Flat.Sim.loop (Linked.tests E x (by omega : r ≤ q) s t)
    (hc x s ((width_mono (by omega : i ≤ i+2)).trans w))
  refine sim.mono ?_ (Nat.zero_le _)
  exact (Nat.add_le_add (time_add (Nat.lt_succ_self _) (Nat.lt_succ_self _))
    (one_le_time (k := 0))).trans (time_add (by omega) (by omega))

theorem fixed (c : Flat.Block r) : Uniform E (fun _ => c) := by
  induction c with
  | cpu c => exact .cpu (.fixed c)
  | draw i => exact .draw i
  | seq _ _ l h => exact .seq l h
  | branch _ _ _ l h => exact .branch _ l h
  | loop _ _ h => exact .loop _ h

end Uniform
end RAMLib.Parameters

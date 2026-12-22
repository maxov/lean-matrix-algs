import Algorithms.Laplacian.Variants.Shifted.Builder
import Algorithms.Laplacian.Variants.Shifted.Input
import Algorithms.Laplacian.Factor.Storage.Certified
import Algorithms.Laplacian.Solve.Refinement.SparseCost

/-! A run on any supplied tape, including paths that violate the spectral
event, returns the actual refinement iterate. Checking it is optional. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

open MatrixAlgorithms.SparseFactor
open Refinement (resultPtr thresholdAt packed)
variable {τ : ℝ}

open Refinement (answer verdict checkedEnc)

def solve : Block := .seq builder Refinement.query
def checked : Block := .seq targetBuilder (.seq Refinement.query Refinement.verify)

def charge (n m r p : ℕ) (z : Store (n+1)) :=
  budget n m r z + Refinement.cost n m z.draws p

def overhead (n m : ℕ) := 7 + Refinement.checkTime n m

theorem cost_mono {i j : ℕ} (h : i ≤ j) (n m p : ℕ) :
    Refinement.cost n m i p ≤ Refinement.cost n m j p := by
  unfold Refinement.cost Refinement.stepCost
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem solve_nonneg_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r) (h : Source a r supply w s)
    (wide : 4*a.bits < 2^w) :
    let z := outcomeNonneg a.G a.x nn hr supply
    ∃ t, ∃ F : Raw a.n a.n, ExecWithin w solve s t (charge a.n a.m r a.bits z) ∧
      Represents z F ∧ slice 17 vectorEnc w (List.ofFn (answer a F)) t ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (packed a F) := by
  obtain ⟨d,F,build,ok,cap,sys,store,_,zero⟩ := builder_nonneg_spec nn hr h
  obtain ⟨t,run,out,sys',keep,_⟩ := Refinement.query_spec a F zero sys store
    ⟨room_of_cap (F := F) cap h.fit,wide⟩
  exact ⟨_,_,build.seq (run.mono (cost_mono ok.length ..)),ok,out,sys',keep⟩

theorem solve_spec (pos : ∀ i, 0 < a.x i) (hr : 0 < r) (h : Source a r supply w s)
    (wide : 4*a.bits < 2^w) :
    let z := outcome a.G a.x pos hr supply
    ∃ t, ∃ F : Raw a.n a.n, ExecWithin w solve s t (charge a.n a.m r a.bits z) ∧
      Represents z F ∧ slice 17 vectorEnc w (List.ofFn (answer a F)) t ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (packed a F) :=
  solve_nonneg_spec (fun i => (pos i).le) hr h wide

theorem checked_spec (pos : ∀ i, 0 < a.x i) (hr : 0 < r) (h : Source a r supply w s)
    (wide : 4*a.bits < 2^w) (target : s.mem (cache a+1) = .inr τ) :
    let z := outcome a.G a.x pos hr supply
    ∃ t, ∃ F : Raw a.n a.n, ExecWithin w checked s t
        (charge a.n a.m r a.bits z + overhead a.n a.m) ∧
      Represents z F ∧ slice 17 checkedEnc w (List.ofFn (answer a F),verdict a (answer a F) τ) t ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (packed a F) := by
  obtain ⟨d,F,build,ok,zero,sys,store,cell,room⟩ := targetBuilder_spec pos hr h target
  obtain ⟨u,run,⟨p,ptr,_,_,data,_⟩,sys',keep,frame,last⟩ :=
    Refinement.query_spec a F zero sys store ⟨room,wide⟩
  obtain rfl := Sum.inl.inj (ptr.symm.trans last)
  have target' := (frame (thresholdAt (resultPtr a F) a.n)
    (.inr (by unfold thresholdAt; omega))).trans cell
  have sep : cache a ≤ resultPtr a F := Nat.le_add_right _ _
  obtain ⟨t,check,out,mem⟩ := Refinement.verify_spec (a := a) (y := answer a F)
    sys' last data target' sep room
  refine ⟨_,_,(build.seq ((run.mono (cost_mono ok.length ..)).seq check)).mono ?_,
    ok,out,keepSlice sys' ?_,keepSlice keep ?_⟩
  · unfold charge overhead
    omega
  · intro i hi
    rw [Refinement.size] at hi
    exact mem _ (by omega)
  exact fun i hi => mem _ (by unfold resultPtr; omega)

end
end GraphAlgorithms.Elim.Incidence.Machine

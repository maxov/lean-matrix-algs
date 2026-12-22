import Algorithms.Laplacian.Factor.Uniform.Factor
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Solve

/-! Run a single random factorization and reuse its packed output
through every refinement round, even on spectrally bad paths. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Laplacian (problem prepTime)
noncomputable section
variable {n m r k p : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {δ : ℝ}

def solve : Flat.Block 24 := .seq factor (.cpu Refinement.query)

def solvePlan (s : Online.Source) (n m r p : ℕ) : Plan :=
  ⟨(factorPlan s n m r).base+Refinement.cost n m 0 p,
    (factorPlan s n m r).perDraw+4*p*34⟩

theorem solve_work (s : Online.Source) (p : ℕ) (z : Discrete.Result (n+1)) :
    (solvePlan s n m r p).time z =
      prepTime n+62+work s n m r z+Refinement.cost n m z.1.draws p+1 := by
  simp only [Plan.time,solvePlan,factorPlan,work,Refinement.cost,Refinement.stepCost]
  ring

def SolveRep (G : Graph n m) (b : Vec n) (p w : ℕ)
    (z : Discrete.Result (n+1)) (out : Flat.Exit 24) :=
  ∃ F : Raw n n, Represents z.1 F ∧ (∃ C, Laplacian.Encodes F C) ∧ Returns w out
    (vectorEnc.encode (List.ofFn (Refinement.answer (problem G b p) F)))

theorem solve_spec (G : Graph n m) (b : Vec n) (p : ℕ) (hr : 0 < r)
    (accuracy : Accuracy n r k (1/2)) (nn : 0 ≤ δ)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ src.width)
    (space : Space src (n+1) ((m+n)*r) δ) (fit : solve.size < 2^src.width) :
    Execution G hr src k δ (solvePlan src n m r p) solve 17 (entry G b p r src)
      (SolveRep G b p src.width) := by
  let a := problem G b p
  have low : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ src.width :=
    (Nat.mul_le_mul (by decide : 8 ≤ 12) (Nat.succ_le_succ (Nat.log_mono_right
      (show volume n m r ≤ scale n m r p from Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))).trans hw
  have place := Flat.Placed.top (s := src) solve 17 fit
  apply Plan.contract _ nn accuracy
  intro v H f nf ok
  apply construct (src := src) (G := G) (b := b) (p := p) (u := 0) (c := 0) hr
    rfl (initial_slice _) low space place.left
  intro z F t out
  obtain ⟨_,room,bits⟩ := fits_scale a r hw
  have safe : Refinement.room a F src.width :=
    ⟨room_of_cap (a := a) (r := r) (F := F) out.bound room,bits⟩
  obtain ⟨y,run,vec,_⟩ := Refinement.query_spec a F out.zero out.input out.packed safe
  have steps := run.mono (cost_mono out.represents.length n m p)
  obtain ⟨valid,mem⟩ := returned (src := src) vec
  apply Tally.cpu place.right steps
  rw [show 0+factor.size+Refinement.query.size = solve.size by simp [solve,Flat.Block.size]]
  apply Plan.finish _ nn _ (by omega) (solve.halt 17 fit valid) (nf z)
    (ok z _ ⟨F,out.represents,by
      obtain ⟨C,enc,_⟩ := Laplacian.encoded G hr (out.path (fun _ => le_rfl) hr) out.represents
      exact ⟨C,enc⟩,mem⟩)
  rw [solve_work]
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

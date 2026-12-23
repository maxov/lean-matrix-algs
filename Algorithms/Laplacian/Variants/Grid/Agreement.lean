import Algorithms.Laplacian.Variants.Grid.CheckedCost
import Algorithms.Machine.RAM.ClockSlice

/-! The compact stream and its indexed interpretation return identical
checked slices on the joint event. This applies to every right-hand side
and every threshold on the same successful stream. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Clock MatrixAlgorithms.SparseFactor
open Refinement (answer verdict checkedEnc)
noncomputable section

variable {n m k p w : ℕ} (G : Graph n m) (d b : Vec n) (pos : ∀ i, 0 < d i)
  (τ : ℝ) {u : Words.State}

def observed (a : Refinement.Problem) (τ : ℝ) (k w : ℕ) (u : Words.State) :=
  let c := checkedJob a τ (logCopies a.n k) k
  readSlice w c.program c.fuel (c.entry u) (a.n+2)

def interpreted (G : Graph n m) (d b : Vec n) (p k : ℕ) (pos : ∀ i, 0 < d i)
    (u : Words.State) :=
  let r := logCopies n k
  Discrete.tickets G d pos (logCopies_pos n k) (k := k)
    (Words.words (base G b p r) (Discrete.count n m r k) (Discrete.bits n m r k) u)

theorem checked_length (y : Vec n) (flag : Bool) :
    (checkedEnc.encode (List.ofFn y,flag)).length = n+2 := by
  change (vectorEnc.encode (List.ofFn y) ++ encBool.encode flag).length = _
  rw [List.length_append,vector_length,encBool_encode,List.length_singleton]

/-- Any representation of the successful elimination trace yields
the exact slice returned by the indexed program, including the flag. -/
theorem indexed_answer (hw : Wide n m (logCopies n k) p k w)
    {u : Supply (n+1) ((m+n)*logCopies n k)} (fast : Sampler.Fast G d pos k u)
    {F : Raw n n} (rep : Represents (outcome G d pos (logCopies_pos n k) u) F) :
    let a := systemInput G d b p
    let req := request G d pos (logCopies_pos n k) b p u
    readSlice (M := real) w (Machine.checked.program 17) (workLimit n m k p)
        (.initList (.inl 0) (targetEnc.encode (req,τ))) (n+2) =
      some (checkedEnc.encode (List.ofFn (answer a F),verdict a (answer a F) τ)) := by
  let a := systemInput G d b p
  let r := logCopies n k
  let req := request G d pos (logCopies_pos n k) b p u
  obtain ⟨H,j,rep',right,bound⟩ := checked_execute req τ (width_limits hw).1
  have hd : req.trace.draws ≤ drawLimit n m r k := fast.2.1
  have cost : j ≤ workLimit n m k p := by
    have init := (budget_le (outcome_path req.G req.x req.pos req.positive req.supply)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _)
    change budget n m r req.trace ≤ fixed n m r +
      (Elim.rate ((m+n)*r)+109)*drawLimit n m r k at init
    have q := cost_mono hd n m p
    apply bound.trans
    change budget n m r req.trace + Refinement.cost n m req.trace.draws p + overhead n m + 1 ≤
      fixed n m r + (Elim.rate ((m+n)*r)+109)*drawLimit n m r k +
      (Refinement.cost n m (drawLimit n m r k) p+1) + overhead n m
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add init q) _) _).trans_eq
      (by omega)
  have same : answer a F = answer a H := Refinement.answer_congr a
    (rep.action.trans rep'.action.symm) (funext fun i => (rep.pivot i).trans (rep'.pivot i).symm)
  have rx := readSlice_eq right cost
  rw [checked_length] at rx
  dsimp only
  rw [same]
  exact rx

theorem agreement (hn : 0 < n) (hw : Wide n m (logCopies n k) p k w)
    (written : Supplied G b p (logCopies n k) k u)
    (fast : Sampler.Fast G d pos k (interpreted G d b p k pos u)) :
    let a := systemInput G d b p
    let req := request G d pos (logCopies_pos n k) b p (interpreted G d b p k pos u)
    observed a τ k w u =
      readSlice (M := real) w (Machine.checked.program 17) (workLimit n m k p)
        (.initList (.inl 0) (targetEnc.encode (req,τ))) (n+2) := by
  let a := systemInput G d b p
  let r := logCopies n k
  let req := request G d pos (logCopies_pos n k) b p (interpreted G d b p k pos u)
  have good := (Sampler.fast_iff G d pos (k := k) _).mp fast
  obtain ⟨F,i,rep,le,left⟩ := checked_run G d b p pos (logCopies_pos n k) hn hw τ written good
  have h : req.trace = (Discrete.path (symbols G b p r k u) Fin.succ
      (Elim.setup G d pos r (logCopies_pos n k))).1 :=
    Discrete.outcome_tickets G d pos (logCopies_pos n k) (k := k)
      (Words.words (base G b p r) (Discrete.count n m r k) (Discrete.bits n m r k) u)
  rw [← h] at rep
  have lx := readSlice_eq left le
  rw [checked_length] at lx
  exact lx.trans (indexed_answer G d b pos τ hw fast rep).symm

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

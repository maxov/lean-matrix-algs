import Applications.Cut.Uniform.Solver.Stream
import Algorithms.Laplacian.Variants.Grid.Online

/-! Feed an accepted indexed response back to the live caller.
The entry state may contain the results of earlier requests. -/
noncomputable section
namespace UniformCut.RAM
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n m k p w h v : ℕ} {G : GraphAlgorithms.Graph n m} {d b y : Vec n}
    {τ : ℝ} {s : Data real 6}
local notation "R" => logCopies n k

abbrev Pool (n m k : ℕ) := Machine.Stream.Table n m (logCopies n k) k

def solveTime (n m k p : ℕ) := 10*Machine.Stream.fuel n m (logCopies n k) k p+6

theorem resident_solve (pos : ∀ i, 0 < d i)
    (hn : 0 < n) (hw : Machine.Stream.Wide n m (R) p k w) (room : h+25+2^w ≤ 2^v)
    {words : Pool n m k} (input : Machine.Stream.SuppliedAt (r := (R)) (k := k) G d b p τ h words s)
    (fast : Sampler.Fast G d pos k (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words))
    (good : runChecked G d pos (logCopies_pos n k) b p
        (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words) τ w
        (checkedLimit n m k p) = some y) :
    ∃ t, ExecWithin v (Machine.Stream.resident h) s t (solveTime n m k p) ∧
      (∃ j, t.regs 3 = .inl j ∧ h+25 ≤ j ∧ j+(n+2) ≤ h+25+2^w ∧
        ∀ i, t.mem (j+1+i.val) = .inr (y i)) ∧
      ∀ j, j < h ∨ h+25+2^w ≤ j → t.mem j = s.mem j := by
  unfold runChecked at good
  obtain ⟨xs,eq,ok⟩ := Option.bind_eq_some_iff.mp good
  rw [Refinement.acceptedVector_iff.mp ok] at eq
  obtain ⟨t,run,⟨j,ptr,_,_,data,_⟩,area,keep⟩ := Machine.Stream.resident_agreement
    G d b p pos hn hw τ room input.front words input.pool fast y true eq
  have len := area _ ptr
  change OutputsSlice t.mem j (vectorEnc.encode (List.ofFn y) ++ encBool.encode true) at data
  have vec := (splitCells (l := vectorEnc.encode (List.ofFn y)) (t := encBool.encode true) data).1
  refine ⟨_,run,⟨j,ptr,len.1,len.2,?_⟩,keep⟩
  rw [vector_cells,outputsSlice_cons] at vec
  intro i
  simpa using vec.2 i.val (by simp)

end UniformCut.RAM

import Applications.Cut.Uniform.Solver.Online
import Algorithms.Laplacian.Variants.Grid.Restore

/-! Repeat a checked solve using the same compact table. The caller
may supply a new right-hand side for every invocation. -/
noncomputable section
namespace UniformCut.RAM.Solve
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Online RAMLib.Online.Flat RAMLib.Registers
variable {n m k p w h v q l : ℕ} {G : GraphAlgorithms.Graph n m} {d b y : Vec n}
    {τ : ℝ} {s : Data l} {a : Fin 9 ↪ Fin l} {words : Pool n m k}
local notation "R" => logCopies n k
local notation "N" => Discrete.count n m (R) k

def seven (a : Fin 9 ↪ Fin l) := (Registers.initial (by decide : 7 ≤ 9)).trans a

def reuse (a : Fin 9 ↪ Fin l) (q h n m k : ℕ) : CPU l :=
  .seq (Machine.Stream.restore (seven a) q h n m (logCopies n k) k)
    (rename (WordTable.slots a) (Machine.Stream.resident h))

def reuseTime (n m k p : ℕ) :=
  7*Discrete.count n m (logCopies n k) k+7+solveTime n m k p

theorem reuse_spec (pos : ∀ i, 0 < d i) (hn : 0 < n)
    (hw : Machine.Stream.Wide n m (R) p k w) (room : h+25+2^w ≤ 2^v)
    (input : Cslib.GenericRAM.OutputsSlice s.mem (h+25)
      (Machine.Stream.checkedJob (Machine.systemInput G d b p) τ (R) k).front)
    (data : ∀ i, s.mem (q+i.val) = .inl (words i).val) (safe : q+(N) ≤ h)
    (fast : Sampler.Fast G d pos k (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words))
    (good : runChecked G d pos (logCopies_pos n k) b p
      (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words) τ w
      (checkedLimit n m k p) = some y) :
    ∃ z, Cslib.GenericRAM.ExecWithin v (reuse a q h n m k) s z (reuseTime n m k p) ∧
      Returned a h w s z y := by
  obtain ⟨x,copy,ready,keep,regs⟩ := Machine.Stream.restore_spec (a := seven a)
    (words := words) input data safe hn hw room
  obtain ⟨z,go,out⟩ := supplied (a := a) (words := words) pos hn hw room ready keep
    (fun j hj => regs j (fun i => hj (Registers.initial (show 7 ≤ 9 by decide) i))) fast good
  exact ⟨z,copy.seq go,out⟩

end UniformCut.RAM.Solve

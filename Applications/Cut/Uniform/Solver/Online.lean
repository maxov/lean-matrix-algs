import Applications.Cut.Uniform.Solver.Resident
import Applications.Cut.Uniform.Solver.Adaptive

/-! One adaptive request, including fresh bits and the private
checked solve. The bound applies to any continuation in the same
program. An unsuccessful ticket supply incurs the entire unit loss. -/
noncomputable section
namespace UniformCut.RAM.Solve
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Online RAMLib.Online.Flat RAMLib.Registers
open Cslib.GenericRAM.Algebraic
variable {n m k p w h v pc H T l : ℕ} {G : GraphAlgorithms.Graph n m} {d b : Vec n}
    {τ : ℝ} {s : Data l} {a : Fin 9 ↪ Fin l} {prog : Program l} {score : Score (Exit l)}
    {wide : 2^1 < 2^v}
local notation "copies" => logCopies n k

def call (a : Fin 9 ↪ Fin l) (h n m k : ℕ) : Flat.Block l :=
  .seq (Machine.Stream.draw a h n m (logCopies n k) k)
    (.cpu (rename (WordTable.slots a) (Machine.Stream.resident h)))

def time (src : Online.Source) (n m k p : ℕ) :=
  Machine.Stream.drawTime src n m (logCopies n k) k + solveTime n m k p

structure Returned (a : Fin 9 ↪ Fin l) (h w : ℕ) (s z : Data l) (y : Vec n) : Prop where
  vector : ∃ j, z.regs (a 3) = .inl j ∧ h+25 ≤ j ∧ j+(n+2) ≤ h+25+2^w ∧
    ∀ i, z.mem (j+1+i.val) = .inr (y i)
  frame : ∀ j, j < h ∨ h+25+2^w ≤ j → z.mem j = s.mem j
  regs : ∀ j, (∀ i, a i ≠ j) → z.regs j = s.regs j

/-- A fresh draw and a restored table have the same solver interface.
The frame starts before the table transfer in both cases. -/
theorem supplied {words : Pool n m k} {x : Data l} {y : Vec n} (pos : ∀ i, 0 < d i)
    (hn : 0 < n) (hw : Machine.Stream.Wide n m (copies) p k w) (room : h+25+2^w ≤ 2^v)
    (data : Machine.Stream.SuppliedAt (r := (copies)) (k := k) G d b p τ h words x)
    (keep : ∀ j, j < h ∨ h+25+2^w ≤ j → x.mem j = s.mem j)
    (regs : ∀ j, (∀ i, a i ≠ j) → x.regs j = s.regs j)
    (fast : Sampler.Fast G d pos k (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words))
    (good : runChecked G d pos (logCopies_pos n k) b p
      (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words) τ w
      (checkedLimit n m k p) = some y) :
    ∃ z, Cslib.GenericRAM.ExecWithin v (rename (WordTable.slots a) (Machine.Stream.resident h))
      x z (solveTime n m k p) ∧ Returned a h w s z y := by
  let slot := WordTable.slots a
  obtain ⟨d,⟨j,le,go⟩,⟨q,ptr,lo,hi,vec⟩,fr⟩ := resident_solve (s := view slot x)
    (words := words) pos hn hw room ⟨data.front,data.pool⟩ fast good
  let z := merge slot x d
  have ret : Returned a h w s z y := by
    refine ⟨⟨q,?_,lo,hi,vec⟩,fun j hj => (fr j hj).trans (keep j hj),?_⟩
    · exact (Registers.read slot x d 3).trans ptr
    · exact fun j hj => (other slot x d j (fun i => hj (Registers.initial
        (show 6 ≤ 9 by decide) i))).trans (regs j hj)
  have cpu : Cslib.GenericRAM.ExecWithin v (rename slot (Machine.Stream.resident h)) x z
      (solveTime n m k p) := ⟨_,le,Registers.exec slot go⟩
  exact ⟨z,cpu,ret⟩

theorem call_spec (place : Placed (Source.coin v wide) prog pc (call a h n m k))
    (input : Cslib.GenericRAM.OutputsSlice s.mem (h+25)
      (Machine.Stream.checkedJob (Machine.systemInput G d b p) τ (copies) k).front)
    (pos : ∀ i, 0 < d i) (hn : 0 < n) (hw : Machine.Stream.Wide n m (copies) p k w)
    (room : h+25+2^w ≤ 2^v) (timed : score.deadline = true)
    (P : Adaptive.Tickets n m k → Prop) (f : Adaptive.Tickets n m k → ℝ)
    (miss : ∀ u, ¬ P u → 1 ≤ f u)
    (valid : ∀ u, P u → Sampler.Fast G d pos k u ∧ ∃ y,
      runChecked G d pos (logCopies_pos n k) b p u τ w (checkedLimit n m k p) = some y)
    (done : ∀ u y z, P u →
      runChecked G d pos (logCopies_pos n k) b p u τ w (checkedLimit n m k p) = some y →
      Returned a h w s z y →
      Bound (step (Source.coin v wide) prog) score (pc+(call a h n m k).size,z) H T (f u)) :
    Bound (step (Source.coin v wide) prog) score (pc,s) H
      (time (Source.coin v wide) n m k p+T) ((Sampler.binary.law G d pos k).mean f) := by
  let sample := Discrete.tickets G d pos (logCopies_pos n k) (k := k)
    (R := Discrete.alphabet n m (copies) k)
  have free (j q) : score.pay j q = 0 := by
    simp [Score.pay,(score.limited timed).1,(score.limited timed).2.1]
  have run := Machine.Stream.draw_spec (score := score) (H := H) (T := solveTime n m k p+T)
    place.left input hn hw room (fun t => f (sample t)) (by
      intro t x data keep regs
      by_cases ok : P (sample t)
      · obtain ⟨fast,y,good⟩ := valid _ ok
        obtain ⟨z,cpu,ret⟩ := supplied (a := a) (words := t) pos hn hw room
          data keep regs fast good
        rw [← zero_add (f (sample t)),← free (solveTime n m k p) 0]
        apply Bound.cpu place.right cpu
        simpa only [call,Flat.Block.size,Nat.add_assoc] using done _ _ _ ok good ret
      · exact (Bound.late timed).mono le_rfl le_rfl (miss _ ok))
  rw [free,zero_add] at run
  rw [time,Nat.add_assoc]
  exact run

end UniformCut.RAM.Solve

import Applications.Cut.Uniform.Solver.Clocked
import Algorithms.Laplacian.Variants.Grid.Agreement

/-! Pass the checked solver's full output from the compact grid to the
numerical game. The same successful word buffer serves every eligible
right-hand side, even when the previous output determines the next one. -/
noncomputable section
namespace UniformCut.RAM
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open Cslib.GenericRAM.Algebraic RAMLib
variable {n m k p w : ℕ} {G : GraphAlgorithms.Graph n m} {d : Vec n} {C τ L D W : ℝ}

def streamResult (G : GraphAlgorithms.Graph n m) (d rhs : Vec n) (p k : ℕ)
    (τ : ℝ) (w : ℕ) (u : Words.State) :=
  (Machine.Stream.observed (Machine.systemInput G d rhs p) τ k w u).bind
    (Refinement.acceptedVector n)

theorem stream_eq (pos : ∀ i, 0 < d i) (rhs : Vec n)
    (hn : 0 < n) (wide : Machine.Stream.Wide n m (logCopies n k) p k w)
    {u : Words.State} (written : Machine.Stream.Supplied G rhs p (logCopies n k) k u)
    (fast : Sampler.Fast G d pos k (Machine.Stream.interpreted G d rhs p k pos u)) :
    streamResult G d rhs p k τ w u =
      runChecked G d pos (logCopies_pos n k) rhs p
        (Machine.Stream.interpreted G d rhs p k pos u) τ w (checkedLimit n m k p) := by
  unfold streamResult
  rw [Machine.Stream.agreement G d rhs pos τ hn wide written fast]
  rfl

def Accepted (G : GraphAlgorithms.Graph n m) (d rhs : Vec n) (p : ℕ) (τ : ℝ)
    (out : Words.Output) :=
  ∃ y, out = Refinement.checkedEnc.encode (List.ofFn y,true) ∧ Pass G d rhs y τ ∧
    SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ((2:ℝ)^p)⁻¹

theorem binary_checked (box : SDD.Bounds d G.weight L D W) (edges : ∀ i, G.src i ≠ G.dst i)
    (hn : 0 < n) (hk : 0 < k) (nn : 0 ≤ C) (pos : 0 ≤ τ)
    (prec : ((2:ℝ)^p)⁻¹ ≤ SDD.tolerance (List.finRange m) L D W C τ)
    (rhs : Vec n) (size : Spectral.dot (List.finRange n) rhs rhs ≤ C^2)
    (wide : Machine.Stream.Wide n m (logCopies n k) p k w) :
    let r := logCopies n k
    (Machine.Stream.checkedJob (Machine.systemInput G d rhs p) τ r k).Guarantee .bit w
      (Discrete.sourceTime n m k + Machine.Stream.fuel n m r k p)
      (Machine.Stream.requests .bit n m r k) (4/(k:ℝ)) (Accepted G d rhs p τ) := by
  refine Machine.Stream.checked_joint G d rhs p .bit box.pos hn hk wide τ _ ?_
  intro u z good F rep a
  let b := Machine.request G d box.pos (logCopies_pos n k) rhs p u
  have approx := accurate_answer (b := b) box good rep
  have graph : UniformCut.Graph (List.finRange n) (List.finRange m) G.src G.dst :=
    ⟨List.mem_finRange,List.mem_finRange,List.nodup_finRange _,List.nodup_finRange _,edges⟩
  have pass := SDD.passes_of_approx graph box size nn pos (by positivity) prec approx
  exact ⟨Refinement.answer a F,by rw [(verdict_eq a (Refinement.answer a F) τ).mpr pass],pass,approx⟩

end UniformCut.RAM

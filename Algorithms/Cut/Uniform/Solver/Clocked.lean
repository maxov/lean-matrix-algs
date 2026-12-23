import Algorithms.Laplacian.Solve.Refinement.Decode
import Algorithms.Cut.Uniform.Solver.NearLinearWork
import Algorithms.Machine.RAM.ClockSlice

/-! A bounded call to the shifted solver. A fault or a deadline miss
returns no slice. A completed call includes its residual verdict. -/
noncomputable section
namespace UniformCut.RAM
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Clock
variable {n m r p limit : ℕ} {G : GraphAlgorithms.Graph n m} {d : Vec n} {C τ : ℝ}
  {u : Supply (n+1) ((m+n)*r)}

def clocked (b : Machine.Request) (τ : ℝ) (w fuel : ℕ) :=
  readSlice (M := real) w (Machine.checked.program 17) fuel
    (.initList (.inl 0) (Machine.targetEnc.encode (b,τ))) (b.n+2)

def Timed (G : GraphAlgorithms.Graph n m) (d : Vec n) (p r limit : ℕ) (C τ : ℝ)
    (u : Supply (n+1) ((m+n)*r)) : Prop :=
  ∃ (pos : ∀ i, 0 < d i) (hr : 0 < r), ∀ rhs, Spectral.dot (List.finRange n) rhs rhs ≤ C^2 →
    ∀ w, Cslib.WordRAM.logWidth 12 (Machine.scale n m r p) ≤ w →
      let b := Machine.request G d pos hr rhs p u
      ∃ y, clocked b τ w (limit + Machine.overhead n m) =
        some (Refinement.checkedEnc.encode (List.ofFn y,true)) ∧
        Pass G d rhs y τ ∧ SDD.Approx (List.finRange n) (List.finRange m)
          G.src G.dst d G.weight rhs y ((2:ℝ)^p)⁻¹

theorem Checked.timed (h : Checked G d p r limit C τ u) : Timed G d p r limit C τ u := by
  obtain ⟨pos,hr,all⟩ := h
  refine ⟨pos,hr,?_⟩
  intro rhs norm w wide b
  obtain ⟨y,j,run,le,pass,approx⟩ := all rhs norm w wide
  refine ⟨y,?_,pass,approx⟩
  have length : (Refinement.checkedEnc.encode (List.ofFn y,true)).length = n+2 := by
    change (vectorEnc.encode (List.ofFn y) ++ encBool.encode true).length = _
    rw [List.length_append,vector_length,encBool_encode,List.length_singleton]
  have out := readSlice_eq run le
  rw [length] at out
  exact out

def runChecked (G : GraphAlgorithms.Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (rhs : Vec n) (p : ℕ) (u : Supply (n+1) ((m+n)*r))
    (τ : ℝ) (w fuel : ℕ) : Option (Vec n) :=
  (clocked (Machine.request G d pos hr rhs p u) τ w fuel).bind (Refinement.acceptedVector n)

theorem Timed.run (h : Timed G d p r limit C τ u) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (rhs : Vec n) (norm : Spectral.dot (List.finRange n) rhs rhs ≤ C^2)
    {w : ℕ} (wide : Cslib.WordRAM.logWidth 12 (Machine.scale n m r p) ≤ w) :
    ∃ y, runChecked G d pos hr rhs p u τ w (limit + Machine.overhead n m) = some y ∧
      Pass G d rhs y τ ∧ SDD.Approx (List.finRange n) (List.finRange m)
        G.src G.dst d G.weight rhs y ((2:ℝ)^p)⁻¹ := by
  obtain ⟨_,_,all⟩ := h
  obtain ⟨y,eq,pass,approx⟩ := all rhs norm w wide
  exact ⟨y,by rw [runChecked,eq,Option.bind_some,Refinement.acceptedVector_encode],pass,approx⟩

end UniformCut.RAM

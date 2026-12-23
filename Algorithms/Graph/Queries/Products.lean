import Algorithms.Graph.Queries.Serve

/-! Read the answers as products of the all-demand operator. Its abstract
matrix indexes rows via an arbitrary finite equivalence. The physical
representation uses level order, then the vertex enumeration. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) {w p q r a x n k : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V
open Matrix

variable (ps : List (V → V))

def ordered (z : Vec (Fintype.card (Row ps))) :=
  (List.ofFn fun i : Fin ps.length => column fun v : V =>
    z (Fintype.equivFin (Row ps) (i,v))).flatten

theorem forward_product (d : V → ℝ) :
    answer G ps (.forward d) = ordered ps ((G.operator ps).matrix *ᵥ COO.flatten d) := by
  rw [answer,operator,COO.groups_mul,ordered]
  simp only [COO.flatten_at]
  change forwardCells G ps d = (List.ofFn ((column ∘ image G d) ∘ ps.get)).flatten
  rw [← List.map_ofFn,List.ofFn_get,forwardCells,List.flatMap_def]

theorem transpose_product (y : ℕ → V → ℝ) :
    answer G ps (.transpose y) = fieldCells ((G.operator ps).matrixᵀ *ᵥ
      COO.flatten (fun iv : Row ps => y iv.1.val iv.2)) := by
  rw [operator,COO.groups_transpose]
  rfl

variable {G ps} {qs : List (Request V)}

/-- Call the same operator again, preserving the first answers. The next
input may itself be a previous output. The caller supplies its location
and enough room to write the new answers and the two temporary vectors. -/
theorem Served.more {b c : ℕ} (old : Served G ps qs q x a s) (more : List (Request V))
    (wide : 1 < 2^w) (data : OutputsSlice s.mem b (inputs ps.length more))
    (start : x ≤ b) (src : b+inputSize N ps.length (schedule more) ≤ c)
    (retain : x+inputSize N ps.length (schedule qs) ≤ c)
    (prev : a+outputSize N ps.length (schedule qs) ≤ c)
    (room : c+outputSize N ps.length (schedule more)+N+N < 2^w) :
    ∃ t, ExecWithin w (batch N ps.length 0 q (schedule more) b c) s t
        (queryTime N ps.length (schedule more)) ∧
      Served G ps qs q x a t ∧ Served G ps more q b c t := by
  have next := old.operator.keep start (t := s) (fun _ _ => rfl)
  obtain ⟨t,run,out,keep⟩ := next.batch more wide data src room
  refine ⟨_,run,⟨old.operator.keep le_rfl (fun j hj => keep j (by omega)),?_,?_⟩,
    next.keep le_rfl (fun j hj => keep j (by omega)),?_,out⟩
  · exact Record.keepSlice old.requests fun j _ hi => keep j (by rw [inputs_length] at hi; omega)
  · exact Record.keepSlice old.results fun j _ hi => keep j (by rw [answers_length] at hi; omega)
  exact Record.keepSlice data fun j _ hi => keep j (by rw [inputs_length] at hi; omega)

end GraphAlgorithms.Congestion.Network.Queries

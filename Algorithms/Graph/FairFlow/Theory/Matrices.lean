import Algorithms.Graph.FairFlow.Theory.RowOrder
import Algorithms.Graph.FairFlow.Theory.Readout
import Algorithms.Matrix.Sparse.Theory.Entries

/-! Two sparse matrices and their transposes implement the four
linear maps in a balance game. The incidence stream keeps both
entries of a loop. Zero boundaries have zero weight. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V)
open MatrixAlgorithms Matrix

def incidenceTable :=
  COO.entries (fun z : E × Bool => if z.2 then G.src z.1 else G.dst z.1)
    Prod.fst (fun z => signOf z.2)

theorem incidence_net (f : E → ℝ) :
    G.incidenceTable.matrix *ᵥ COO.flatten f = COO.flatten (G.net f) := by
  funext l
  obtain ⟨v,rfl⟩ := (Fintype.equivFin V).surjective l
  rw [incidenceTable,COO.entries_mul,COO.flatten_at,Fintype.sum_prod_type,net]
  apply sum_congr rfl
  intro i _
  simp [signOf,column,sub_mul,ite_mul]
  split_ifs <;> ring

omit [DecidableEq V] in
theorem incidence_gradient (p : V → ℝ) :
    G.incidenceTable.matrixᵀ *ᵥ COO.flatten p = COO.flatten (G.gradient p) := by
  classical
  funext l
  obtain ⟨e,rfl⟩ := (Fintype.equivFin E).surjective l
  rw [incidenceTable,COO.entries_transpose,COO.flatten_at,Fintype.sum_prod_type]
  simp [signOf,gradient,sub_eq_add_neg]

def balanceTable := COO.systemIn (fun j : I × Bool => C j.1)
  (fun j => signOf j.2 / (2 * G.cut (C j.1))) (signedOrder I)

def testEntries (C : I → Finset V) := ∑ i, (C i).card

omit [DecidableEq V] [Fintype V] in
theorem balance_size : Fintype.card ((j : I × Bool) × ↥(C j.1)) = 2*testEntries C := by
  rw [COO.system_size (fun j : I × Bool => C j.1),Fintype.sum_prod_type,testEntries,mul_sum]
  simp [two_mul]

theorem balance_readout (d : V → ℝ) :
    (G.balanceTable C).matrix *ᵥ COO.flatten d = signedVector (G.readout C d) := by
  rw [balanceTable,COO.systemIn_mul,signedVector]
  congr 1
  funext j
  rw [readout,div_mul_eq_mul_div]

theorem balance_prices (w : I × Bool → ℝ) :
    (G.balanceTable C).matrixᵀ *ᵥ signedVector w = COO.flatten (G.prices C w) := by
  rw [balanceTable,signedVector,COO.systemIn_transpose]
  congr 1
  funext v
  apply sum_congr rfl
  intro j _
  rw [div_mul_eq_mul_div,mul_comm]

end GraphAlgorithms.Congestion.Network

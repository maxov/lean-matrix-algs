import Algorithms.Graph.Electrical.Mass
import Algorithms.Graph.Electrical.Theory.Walk

namespace GraphAlgorithms.Electrical
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {x y : Vec n} {S : Finset (Fin n)}

structure Instance where
  n : ℕ
  m : ℕ
  graph : Graph n m
  side : Finset (Fin n)

def request (a : Instance) : Request := ⟨a.n,a.m,a.graph,Cut.indicator a.side⟩

def inputEnc : ValueEncoding real Instance :=
  enc.comap request (by
    rintro ⟨n,m,G,X⟩ ⟨u,v,H,Y⟩ eq
    simp only [request,Request.mk.injEq] at eq
    obtain ⟨rfl,rfl,graph,x⟩ := eq
    have same := eq_of_heq x
    have e : X = Y := by
      ext i
      have val := congrFun same i
      by_cases a : i ∈ X <;> by_cases b : i ∈ Y <;> simp [Cut.indicator,a,b] at val ⊢
    rw [eq_of_heq graph,e])

abbrev outputEnc := encProd vectorEnc (encProd vectorEnc encReal)

def answer (a : Instance) : List ℝ × List ℝ × ℝ :=
  (List.ofFn (P a.graph *ᵥ Cut.indicator a.side), List.ofFn (current a.graph a.side),
    ∑ i ∈ a.side, ∑ j ∈ a.sideᶜ, P a.graph i j)

namespace Measured

theorem escape_prob (h : Measured G S p s) :
    s.mem (mass p n m) = .inr (∑ i ∈ S, ∑ j ∈ Sᶜ, P G i j) := by
  rw [← escape]
  exact h.amount

open Filter Topology in
/-- The actual output cell contains the limit of the stopped process. -/
theorem escape_limit (h : Measured G S p s) :
    ∃ r, s.mem (mass p n m) = .inr r ∧
      Tendsto (fun k => ∑ i ∈ S, ∑ j ∈ Sᶜ, stopped G k i j) atTop (𝓝 r) :=
  ⟨_,h.escape_prob,tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => endpoint_law G i j⟩

theorem result (h : Measured G S p s) (room : mass p n m < 2^w) :
    slice 16 outputEnc w (answer ⟨n,m,G,S⟩) s := by
  let a := P G *ᵥ Cut.indicator S
  let b := Electrical.current G S
  let z := ∑ i ∈ S, ∑ j ∈ Sᶜ, P G i j
  have off : mass p n m = p+1+n+1+m := rfl
  have flowAddr : flow p n = p+1+n := rfl
  have l : OutputsSlice s.mem p (vectorEnc.encode (List.ofFn a)) :=
    vector_slice.mpr ⟨h.voltage.len,h.voltage.data⟩
  have r : OutputsSlice s.mem (flow p n) (vectorEnc.encode (List.ofFn b)) :=
    vector_slice.mpr ⟨h.len,h.current⟩
  have cells : outputEnc.encode (answer ⟨n,m,G,S⟩) =
      vectorEnc.encode (List.ofFn a) ++ (vectorEnc.encode (List.ofFn b) ++ [.inr z]) := rfl
  refine ⟨p,h.voltage.ret,by omega,?_,?_,?_⟩
  · rw [cells,List.length_append,List.length_append,vector_length,vector_length,List.length_singleton]
    omega
  · rw [cells]
    apply joinSlices l
    rw [vector_length,show p+(n+1) = flow p n by omega]
    apply joinSlices r
    rw [vector_length,show flow p n+(m+1) = mass p n m by omega,outputsSlice_cons]
    exact ⟨h.escape_prob,by simp [OutputsSlice]⟩
  · rw [cells,vector_cells,vector_cells]
    intro v hv
    simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at hv
    rcases hv with (rfl|⟨i,rfl⟩)|(rfl|⟨j,rfl⟩)|rfl
    · exact decide_eq_true (show n < 2^w by omega)
    · rfl
    · exact decide_eq_true (show m < 2^w by omega)
    all_goals rfl

end Measured

end
end GraphAlgorithms.Electrical

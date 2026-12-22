import Algorithms.Laplacian.Factor.Storage.Setup.Input

/-! All dimensions are in the problem and the split count. In the checked
variant the next cell holds a threshold instead of a redundant tape length. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

variable {N : ℕ}

def rawTickets (u : Supply N M) : List (ℕ ⊕ ℝ) :=
  List.ofFn fun i => .inr (tickets u i)

def targetEnc : ValueEncoding real (Request × ℝ) where
  encode b := Refinement.enc.encode b.1.toProblem ++
    (.inl b.1.r :: .inr b.2 :: rawTickets b.1.supply)
  append_inj := by
    rintro ⟨⟨a,r,_,_,s⟩,x⟩ ⟨⟨b,k,_,_,t⟩,y⟩ xs ys h
    simp only [List.append_assoc,List.cons_append] at h
    obtain ⟨rfl,h⟩ := Refinement.enc.append_inj h
    simp only [List.cons.injEq,Sum.inl.injEq,Sum.inr.injEq] at h
    obtain ⟨rfl,rfl,tail⟩ := h
    obtain ⟨eq,rfl⟩ := List.append_inj tail (by simp [rawTickets])
    have same := List.ofFn_injective eq
    rw [show s = t from tickets_injective (funext fun i => Sum.inr.inj (congrFun same i))]
    exact ⟨rfl,rfl⟩

theorem unpackTarget (b : Request) (τ : ℝ) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (targetEnc.encode (b,τ))) (wide : b.r < 2^w)
    (fit : (arena b.toProblem b.r).high < 2^w) :
    Source b.toProblem b.r b.supply w s ∧ s.mem (cache b.toProblem+1) = .inr τ := by
  obtain ⟨input,rest⟩ := MatrixAlgorithms.split (l := Refinement.enc.encode b.toProblem)
    (r := .inl b.r :: .inr τ :: rawTickets b.supply) data
  rw [Refinement.size,zero_add,outputsSlice_cons,outputsSlice_cons] at rest
  refine ⟨⟨zero,input,rest.1,loaded ?_,wide,fit⟩,rest.2.1⟩
  intro i
  simpa [rawTickets,arena] using rest.2.2 i.val (by simp [rawTickets])

end
end GraphAlgorithms.Elim.Incidence.Machine

import Algorithms.Machine.Compilation.RAM.Input

/-! Follow the returned pointer and extract the first rational
cell. Both register and memory lookups are charged. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w b : ℕ}

def retrieve (c : Cursor) := (read c.2.2 (result c).2.1).2.2

open Proc in
def retrieveCode : Proc retrieve :=
  let s := snd ℕ Store
  let v := ((fst ℕ Store).pair (s.thenDo (fst _ _))).thenDo fetch
  getQ (((getN v).pair (s.thenDo (snd _ _))).thenDo fetch)

theorem single {p : Program M r} {l : List Cell} {q : ℚ} {steps N T : ℕ}
    (h : ExecutesSlice w p (.initList (.inl 0) (l.map val)) [.inr q] steps)
    (size : (encode l).length ≤ N) (time : steps ≤ T) :
    ∃ u, Q.val u = q ∧ Priced (program p initCode retrieveCode) (encode l) (encode u)
      (budget p initCode retrieveCode T N) := by
  obtain ⟨t,m,v,ptr,run,halt,rfl,addr,output,_⟩ := h
  rw [← init_eq] at run
  obtain ⟨z,mem,res,cost⟩ := priced initCode retrieveCode l run halt size time
  refine ⟨_,?_,cost⟩
  have eq : (result z).2.1 = ptr := address_eq (w := w) (res ▸ addr)
  unfold retrieve
  rw [eq]
  apply field_eq
  change (decode (r := r) z.2).mem ptr = _
  rw [mem]
  exact output 0 (by simp)

end
end BitComplexity.Wire.RAM

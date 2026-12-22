import Algorithms.Matrix.Sparse.Diffusion.Prepare
import Algorithms.Matrix.Sparse.Diffusion.Write

/-! Build a diffusion record in the space between the mass vector
and the input COO table. Only these masses and the result change. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}

def run : Block := .seq prepare (.seq write (.op (.copy 6 4)))

theorem run_spec (head : Bounds s n) (zero : s.regs 0 = .inl 0)
    (mass : s.regs 18 = .inl q) (out : s.regs 6 = .inl p) (base : s.regs 22 = .inl a)
    (lo : q+n ≤ p) (hi : p+(cells A (d+d)).length ≤ a) (room : a+height z < 2^w)
    (mat : OutputsSlice s.mem a (triplesEnc.encode A.triples)) (vec : Holds s q d) :
    ∃ t, ExecWithin w run s t (40*n+94*z+97) ∧
      OutputsSlice t.mem p (cells A (d+d)) ∧ t.regs 6 = .inl (p+(cells A (d+d)).length) ∧
      (∀ i ∈ ([0,1,22] : List Reg), t.regs i = s.regs i) ∧
      ∀ k, (k < q ∨ q+n ≤ k) → (k < p ∨ p+(cells A (d+d)).length ≤ k) → t.mem k = s.mem k := by
  obtain ⟨u,openTable,start,ptr,fr⟩ := prepare_spec head zero mass out base lo
    (by rwa [length] at hi) room mat vec
  obtain ⟨v,go,ready,addr,data,rest⟩ := write_spec _ u lo hi start ptr
  have back := exec_copy (dst := 6) addr (hi.trans_lt (by omega : a < 2^w))
  refine ⟨_,(openTable.within.seq (go.seq back.within)).mono (by omega),data,rfl,?_,
    fun k hk gk => (rest k gk).trans (fr k hk)⟩
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl
  · exact ready.zero.trans zero.symm
  · exact ready.one.trans head.one.symm
  exact ready.base.trans base.symm

end MatrixAlgorithms.COO.Diffusion

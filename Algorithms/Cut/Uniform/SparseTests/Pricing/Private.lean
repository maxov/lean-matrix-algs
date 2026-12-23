import Algorithms.Cut.Uniform.SparseTests.RAM.Distribution
import Algorithms.Machine.Algebraic.Spill.Slice
import Algorithms.Machine.RAM.Prefix

/-! Run the in-place normalization and pricing pass on a private copy.
Keep the caller's weights and every register above the six local slots. -/
noncomputable section
namespace UniformCut.SparseTests.Pricing
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m z p w v : ℕ} {s : D}

def quoteAt (p : ℕ) : Block :=
  rename (Registers.initial (show 6 ≤ 24 by decide)) (Spill.runSlice p priceFromWeights 21)

def workspace (n m z : ℕ) := last (n+1) n m z+1+m
def time (n m z : ℕ) := 10*(18*n+13*m+48*z+70)+6

theorem quoteAt_spec {a : Stream n m z} {x : Vec n} (zero : s.mem p = .inl 0)
    (input : OutputsSlice s.mem (p+24) (vectorEnc.encode (List.ofFn x) ++ a.raw))
    (wide : 8 ≤ w) (fit : workspace n m z < 2^w) (room : p+24+2^w ≤ 2^v) :
    ∃ t, ExecWithin v (quoteAt p) s t (time n m z) ∧
      slice 3 vectorEnc v (List.ofFn (a.price (Vector.normalized x))) t ∧
      (∀ j, t.regs 3 = .inl j → p+24 ≤ j ∧ j+1+m ≤ p+24+2^w) ∧
      (∀ i : Reg, 6 ≤ i.val → t.regs i = s.regs i) ∧
      ∀ j, j < p ∨ p+24+2^w ≤ j → t.mem j = s.mem j := by
  let f := Registers.initial (show 6 ≤ 24 by decide)
  let d : D := Spill.state 24 p s.mem
  have cells : OutputsSlice d.mem 0 (vectorEnc.encode (List.ofFn x) ++ a.raw) := by
    intro i hi
    simp only [d,Spill.state,zero_add]
    exact input i hi
  obtain ⟨u,run,out⟩ := price_from_weights (s := d) (a := a) (x := x) zero cells wide fit
  obtain ⟨e,go,ans,region,rest⟩ := Spill.runSlice_spec (s := view f s) room run out
  obtain ⟨t,call,eq,keep⟩ := invokeWithin (x := s) (show 6 ≤ 24 by decide) go
  subst e
  obtain ⟨q,ptr,valid,bound,data,ok⟩ := ans
  refine ⟨_,call,⟨q,ptr,valid,bound,data,ok⟩,?_,keep,rest⟩
  intro j hj
  obtain ⟨lo,hi⟩ := region j hj
  rw [vector_length] at hi
  exact ⟨lo,by omega⟩

end UniformCut.SparseTests.Pricing

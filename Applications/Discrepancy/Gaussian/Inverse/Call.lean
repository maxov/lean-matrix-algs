import Applications.Discrepancy.Gaussian.Inverse.Pack

/-! One rational inverse, with the original input lengths preserved
below both scratch areas. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def calculate : Prog := .seq fill (.seq invertGram pack)
def cost (n : ℕ) :=
  fillTime n+((5+MatrixAlgorithms.Elimination.invTime (n+n))+(putTime n+putTime n))

theorem calculate_spec (h : Header s n) (mat : Stored s w 2 (imag n) A) (fit : limit n < 2^w) :
    ∃ t, Exec w calculate s t (cost n) ∧ Header t n ∧ Stored t w 2 (imag n) (inverse A) ∧
      ∀ i, i < 2 ∨ i = 2+n*n → t.mem i = s.mem i := by
  have room : dest n < 2^w := (Nat.le_add_right ..).trans_lt fit
  obtain ⟨a,write,g,src,low⟩ := fill_spec h mat room
  have sp : MatrixAlgorithms.Elimination.Space w (n+n) (work n) (dest n) := ⟨le_rfl,fit⟩
  have unit : 1 < 2^w := by unfold dest work imag at room; omega
  obtain ⟨b,solve,keep,out,f⟩ := invert_spec g.one g.stride g.src g.dst src sp unit
  rw [doubled_inverse] at out
  obtain ⟨t,pull,z,ans,k⟩ := pack_spec (g.keep keep) out
  refine ⟨_,write.seq (solve.seq pull),z,ans,fun i hi => ?_⟩
  have bound : i < work n := by unfold work imag; omega
  exact (k _ hi).trans ((f _ (Or.inl (bound.trans_le (Nat.le_add_right ..)))).trans
    (low _ (Or.inl bound)))

theorem lengths (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩)) :
    s.mem 0 = .inl n ∧ s.mem 1 = .inl (n*n) ∧ s.mem (2+n*n) = .inl (n*n) := by
  change OutputsSlice s.mem 0 (.inl n :: (Rational.vector.encode (List.ofFn (flat (A.map Prod.fst))) ++
    Rational.vector.encode (List.ofFn (flat (A.map Prod.snd))))) at cells
  rw [outputsSlice_cons] at cells
  obtain ⟨l,r⟩ := splitCells cells.2
  rw [vectorSlice] at l
  rw [vectorCells,List.length_cons,List.length_ofFn,vectorSlice] at r
  exact ⟨cells.1,l.1,by rw [show 2+n*n = 0+1+(n*n+1) by omega]; exact r.1⟩

theorem result (h : Header t n) (mat : Stored t w 2 (imag n) A)
    (dim : t.mem 0 = .inl n) (re : t.mem 1 = .inl (n*n)) (im : t.mem (2+n*n) = .inl (n*n)) :
    slice 30 input w ⟨n,A⟩ t := by
  have size := mat.im.fit
  unfold imag at size
  have small : n*n < 2^w := by omega
  have fit := (Nat.le_mul_self _).trans_lt small
  have eq : input.encode ⟨n,A⟩ = .inl n ::
      (Rational.vector.encode (List.ofFn (flat (A.map Prod.fst))) ++
       Rational.vector.encode (List.ofFn (flat (A.map Prod.snd)))) := rfl
  refine ⟨0,h.zero,Nat.two_pow_pos w,?_,?_,?_⟩
  · simp only [eq,Rational.vector,vectorCells,List.length_cons,List.length_append,List.length_ofFn]
    omega
  · rw [eq,outputsSlice_cons]
    refine ⟨dim,joinSlices (vectorSlice.mpr ⟨re,mat.re.cell⟩) ?_⟩
    rw [vectorCells,List.length_cons,List.length_ofFn,show 0+1+(n*n+1) = 2+n*n by omega]
    exact vectorSlice.mpr ⟨im,mat.im.cell⟩
  · intro v hv
    simp only [eq,Rational.vector,vectorCells,List.mem_cons,List.mem_append,List.mem_ofFn] at hv
    rcases hv with rfl | ((rfl | ⟨i,rfl⟩) | (rfl | ⟨i,rfl⟩))
    all_goals simp [admissible,small,fit]

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double

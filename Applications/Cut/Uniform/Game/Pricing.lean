import Applications.Cut.Uniform.Game.Numerical
import Applications.Cut.Uniform.SparseTests.Owners.Install
import Applications.Cut.Uniform.SparseTests.Pricing.Weights

/-! Pricing on an arbitrary turn of a physically ordered board. The
normalized distribution is temporary. Its underlying weights stay live. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms SparseTests RAMLib RAMLib.Algebraic Cslib.GenericRAM
open Cslib.GenericRAM.Algebraic
variable {n m q k w v p r c h : ℕ} {T : Type} {s : D}
    (b : Board n m (Fin q) (Fin k))
    (state : PricedState.State n m (Fin q) T)

def coordinates : Owners.Pairs m q := Owners.pairs (Owners.input b.G b.owner)
def stream := SparseTests.RAM.stream b.coordinates (clipped b)
def vector := SparseTests.RAM.pack state.w

theorem price_eq (tests : b.is = List.finRange q) (levels : b.ls = List.finRange k) :
    b.stream.price (Vector.normalized (vector state)) =
      PricedState.prices b.G b.is b.ls b.owner b.t state := by
  unfold vector stream
  rw [SparseTests.RAM.pack_normalized,SparseTests.RAM.price_eq]
  have norm : (fun i => state.w i /
      CutCertificate.total (RealCut.tests (List.finRange m) (List.finRange q)) state.w) =
      PricedState.shares b.is state := by
    funext i
    rw [PricedState.shares,Weights.normalize,tests,div_eq_mul_inv,mul_comm]
  rw [norm]
  unfold PricedState.prices
  rw [levels]
  rfl

theorem count_le (tests : b.is = List.finRange q) (levels : b.ls = List.finRange k) :
    q ≤ k*n := by
  have bound := tests_bound (graph b.G b.edges) b.layout
  rw [tests,levels] at bound
  simp only [RealCut.tests,List.length_map,List.length_append,List.length_finRange] at bound
  rw [Nat.mul_comm]; omega

structure Resident (p r c : ℕ) (v : ℕ) (s : D) : Prop where
  data : Pricing.Sources p r c b.stream (vector state) s
  tests : s.regs 17 = .inl q
  packed : s.regs 18 = .inl c
  valid : Record.Valid v (Pricing.coords b.stream)

theorem price (tests : b.is = List.finRange q) (levels : b.ls = List.finRange k)
    (res : Resident b state p r c v s)
    (safe : Pricing.Before p r c h (m+q) m b.coordinates.length)
    (room : h+24+2^(Pricing.privateBits n m k) < 2^v) :
    ∃ t, ExecWithin v (Pricing.price m p r h) s t
        (Pricing.cost (m+q) m b.coordinates.length) ∧
      slice 3 vectorEnc v (List.ofFn (PricedState.prices b.G b.is b.ls b.owner b.t state)) t ∧
      (∀ j, t.regs 3 = .inl j → h+24 ≤ j ∧ j+1+m ≤ h+24+2^(Pricing.privateBits n m k)) ∧
      t.regs 8 = s.regs 8 ∧ t.regs 19 = s.regs 19 ∧ Resident b state p r c v t ∧
      ∀ j, j < h ∨ h+24+2^(Pricing.privateBits n m k) ≤ j → t.mem j = s.mem j := by
  have fit := Pricing.workspace_lt (b.count_le tests levels)
    (show b.coordinates.length ≤ m*(1+2*k) from Owners.pairs_bound _)
  obtain ⟨t,run,out,region,idx,num,ptr,score,keep⟩ := Pricing.price_spec res.data res.tests res.packed safe
    res.valid (le_max_left ..) fit room
  rw [b.price_eq state tests levels] at out
  exact ⟨_,run,out,region,idx,score,⟨res.data.keep safe (fun j hj => keep j (.inl hj)),
    num.trans res.tests,ptr.trans res.packed,res.valid⟩,keep⟩

end UniformCut.RAM.Numerical.Board

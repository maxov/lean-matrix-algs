import Applications.Cut.Uniform.Reference.Sketch
import Applications.Cut.Uniform.Game.Update
import Algorithms.Graph.Congestion.Quality

/-! Complete the no-hit turn. Copy the new weights back to their
permanent location before the next price query. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms SparseTests RAMLib RAMLib.Registers RAMLib.Online.Flat
open GraphAlgorithms.Congestion.Network (qualityRat qualityRat_eq qualityBound confidence)
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b} {u : Turn n m}
    {s : Data 25} {T : Type} {a : PricedState.State n m (Fin q) T}
local notation "P" => Work.precision n Work.onlineExponent 5
local notation "A" => rateBase n m k p
local notation "U" => p+n+COO.width m
local notation "C" => Owners.start n m k

def parameter (k : ℕ) : ℚ :=
  2 * qualityRat (k-1) (confidence (k-1) (k-1))

theorem parameter_eq (k : ℕ) :
    (parameter (k+1) : ℝ) = 2 * qualityBound k (confidence k k) := by
  simp [parameter,qualityRat_eq]

theorem Position.resident (h : Position p w s b a) :
    Resident b a ((U)+m) (U) (C) w (view (localReg 1) s) := by
  obtain ⟨j,ptr,_,_,cells,valid⟩ := h.packed.coords
  have eq := Sum.inl.inj (ptr.symm.trans h.packed.ptr)
  subst j
  exact ⟨⟨h.weights,h.clipped,cells⟩,h.packed.tests,h.packed.ptr,valid⟩

theorem Position.before (h : Position p w s b a) :
    Pricing.Before ((U)+m) (U) (C) (Pricing.arena n m k (U)) (m+q) m b.coordinates.length := by
  have small := count_le b h.tests h.levels
  have gap := h.regions.1
  have slots := Owners.pairs_extent (Owners.input b.G b.owner)
  change (C)+1+b.coordinates.length+1+b.coordinates.length ≤ Owners.limit n m k at slots
  constructor <;> unfold Pricing.arena <;> omega

def update (n m k p : ℕ) : CPU 25 :=
  let r := p+n+COO.width m
  rename (localReg 1) (Pricing.update m (r+m) r (updateBase n m k p)
    (estimateAt n m k p) (parameter k))

theorem Position.update (h : Position p w s b a) (param : (parameter k : ℝ) = b.K)
    {med : Vec m} (data : Holds (view (localReg 1) s) (estimateAt n m k p) med) :
    ∃ t, Cslib.GenericRAM.ExecWithin w (Board.update n m k p) s t
        (Pricing.updateTime (m+q) m b.coordinates.length) ∧
      Position p w t b (revise b a a.labels.tail med) ∧ t.regs 8 = s.regs 8 := by
  have room := update_room h.fit
  have fit := sketch_room b.hn (show m ≤ n^2 by simpa using b.cert.length_bound)
  have low : estimateAt n m k p+m ≤ updateBase n m k p := by
    unfold estimateAt updateBase
    omega
  have space : (A) ≤ updateBase n m k p := by
    have safe := pool_safe n m k p
    unfold poolAt walkAt Assembly.buffer at safe
    unfold updateBase sampleBase walkSolver
    have pos := Nat.two_pow_pos (ticketWidth n)
    omega
  have safe : Pricing.Before ((U)+m) (U) (C) (updateBase n m k p)
      (m+q) m b.coordinates.length := by
    have pos := Nat.two_pow_pos (Pricing.privateBits n m k)
    unfold rateBase Pricing.upper at space
    obtain ⟨x,y,z⟩ := h.before
    constructor <;> omega
  have res := h.resident
  have bound : b.coordinates.length ≤ m*(1+2*k) := Owners.pairs_bound _
  obtain ⟨t,⟨j,hj,run⟩,weights,key,num,coord,fr⟩ := Pricing.update_spec res.data res.tests
    res.packed safe res.valid data low (le_max_left ..)
    (Pricing.updateSpace_lt (count_le b h.tests h.levels) bound) room (parameter k)
  rw [param,b.next_eq a h.levels a.labels.tail med] at weights
  let z := merge (localReg 1) s t
  have gap := h.regions.1
  refine ⟨z,⟨j,hj,Registers.exec (localReg 1) run⟩,h.replace ?_ ?_ ?_ ?_ weights,?_⟩
  · exact (Registers.read (localReg 1) s t 17).trans num
  · exact (Registers.read (localReg 1) s t 18).trans coord
  · exact fun i hi => fr i (by omega)
  · exact fun i => (fr (Owners.limit n m k+i.val) (by omega)).trans (h.incumbent i)
  exact (Registers.read (localReg 1) s t 8).trans key

def fast (n m k p : ℕ) : CPU 25 := .seq (sketch n m k p) (update n m k p)

def fastTime (n m q z : ℕ) :=
  Walk.sketchTime n m (tickets n) (Work.precision n Work.onlineExponent 5) + Pricing.updateTime (m+q) m z

theorem Powered.fast (h : Powered p w y b σ u) (param : (parameter k : ℝ) = b.K)
    (miss : y.2.regs 24 ≠ .inl 0) :
    ∃ t, Cslib.GenericRAM.ExecWithin w (Board.fast n m k p) y.2 t (fastTime n m q b.coordinates.length) ∧
      Position p w t b (b.after σ u) ∧ t.regs 8 = y.2.regs 8 ∧
      (b.after σ u).labels = σ.val.labels.tail := by
  obtain ⟨d,go,pos,key,med,data,eq⟩ := h.sketch miss
  obtain ⟨t,put,next,ret⟩ := pos.update param data
  rw [eq]
  exact ⟨t,go.seq put,next,ret.trans key,rfl⟩

end UniformCut.RAM.Numerical.Board

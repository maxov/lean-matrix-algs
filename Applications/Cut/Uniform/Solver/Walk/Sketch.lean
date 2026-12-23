import Applications.Cut.Uniform.Solver.Walk.Batch
import Algorithms.Matrix.Order.MedianAt
import Applications.Cut.Uniform.Game.MedianBatch

/-! The Cauchy rows follow the Gaussian row in the decoded batch. The
result of the private median pass is the vector used by the update. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim CutCertificate
open RAMLib RAMLib.Registers RAMLib.Online.Flat Cslib.GenericRAM
variable {n m k p w v q r c a d l g u : ℕ} {G : GraphAlgorithms.Graph n m}
    {s : RAMLib.Online.Flat.Data 25} {words : Pool n m k} {cap : Vec m} {z : Observed.Draw (Fin n)}
local notation "L" => 72*p

theorem cauchy (stored : OutputsSlice s.mem g (Grid.Coordinates.Decoder.output p z))
    (j : ℕ) (hj : j < 72*p) : Holds (view regs s) (g+n+j*n) (z.2 j) := by
  intro i
  let k := finProdFinEquiv (⟨j,hj⟩,i)
  have h := stored (n+k.val) (by
    rw [Grid.Coordinates.Decoder.length]
    exact Nat.add_lt_add_left k.isLt n)
  unfold Grid.Coordinates.Decoder.output at h
  rw [List.getElem_append_right (by simp)] at h
  simp only [List.length_ofFn,Nat.add_sub_cancel_left,List.getElem_ofFn] at h
  change s.mem (g+(n+k.val)) = .inr (z.2 (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2) at h
  rw [show finProdFinEquiv.symm k = (⟨j,hj⟩,i) from Equiv.symm_apply_apply ..] at h
  have eq : k.val = i.val+n*j := rfl
  rw [eq,show g+(n+(i.val+n*j)) = g+n+j*n+i.val by rw [Nat.mul_comm n]; omega] at h
  exact h

def medianRegs := (Registers.initial (by decide : 6 ≤ 9)).trans RateLoop.sampler

def sketch (r c a q d l g u n m k p : ℕ) : CPU 25 :=
  .seq (probeLoop r c a q d l (g+n) (u+24) n m k p (72*p))
    (rename medianRegs (Tournament.privateRows u m (72*p)))

def sketchTime (n m k p : ℕ) := batchTime n m k p (72*p) +
  (10*(m*(Tournament.sortTime (72*p)+12)+10)+2)

def estimates (G : GraphAlgorithms.Graph n m) (cap : Vec m) (f : Vec n → Vec n)
    (p : ℕ) (z : Observed.Draw (Fin n)) : Vec m :=
  fun e => UniformCut.Sweep.middle (UniformCut.Sweep.sorted ((List.range (72*p)).map
    (fun j => Sketch.sample G.src G.dst G.weight cap (f (z.2 j)) e)))

theorem sketch_spec (h : Fixed G words r c a q d p w v s)
    (safe : l+m ≤ d) (cost : Holds (view regs s) l cap)
    (read : g+n+(L)*n ≤ d) (below : d+n+n+25+2^w ≤ u) (room : u+24+2^w ≤ 2^v)
    (fit : m*(L)+m+4*(L)+1 < 2^w) (wide : 2 < 2^w)
    (data : OutputsSlice s.mem g (Grid.Coordinates.Decoder.output p z))
    (norm : ∀ j, Spectral.dot (List.finRange n) (z.2 j) (z.2 j) ≤ ((2:ℝ)^(p*13))^2) :
    let f := Numerical.resolve G p w (tickets G words)
    ∃ t, ExecWithin v (sketch r c a q d l g u n m k p) s t (sketchTime n m k p) ∧
      Holds (view regs t) (u+24+m*(L)) (estimates G cap f p z) ∧
      (∀ j, j < d+n → t.mem j = s.mem j) ∧ ∀ j, RateLoop.persistent j → t.regs j = s.regs j := by
  intro f
  let sample := fun e j => Sketch.sample G.src G.dst G.weight cap (f (z.2 j)) e
  obtain ⟨t,go,out,fr,save⟩ := probeLoop_spec (u := u+24) (g := g+n) (z := z.2)
    h safe cost read (by omega) (by omega) (by omega) (cauchy (s := s) data) norm
  obtain ⟨b,⟨i,le,last⟩,res,rest⟩ := Tournament.privateRows_spec (s := view medianRegs t)
    (A := (Metered.samples (L) sample).A) (p := u) out fit wide room
  have med : Tournament.medians (Metered.samples (L) sample).A = estimates G cap f p z := by
    funext i
    rw [Tournament.medians,Metered.sample_row]
    rfl
  rw [med] at res
  refine ⟨_,go.seq ⟨i,le,Registers.exec medianRegs (x := t) last⟩,res,
    fun j hj => (rest j (.inl (by omega))).trans (fr j hj),?_⟩
  have off : ∀ i, RateLoop.persistent i → ∀ j, medianRegs j ≠ i := by unfold RateLoop.persistent; decide
  exact fun i hi => (Registers.other medianRegs t b i (off i hi)).trans (save i hi)

end UniformCut.RAM.Walk

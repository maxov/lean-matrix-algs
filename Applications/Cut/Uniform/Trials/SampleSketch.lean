import Algorithms.Graph.Electrical.Probe.Work
import Applications.Cut.Uniform.Spectral.PowerTrial
import Applications.Cut.Uniform.Game.MedianBatch

/-! The numerical probes are inputs. Solving, taking differences, scaling
by capacities and materializing the sample table are all paid here. -/
namespace UniformCut.Tape
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open CutCertificate RealCut Observed GraphAlgorithms.Electrical
open scoped Matrix

noncomputable section
variable {n m w q : ℕ} {D : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}
  (s : Plan G) (p : Experiment D (Fin n)) (d : D)

def directions (q : ℕ) : Dense.Mat q n := Matrix.of fun j => p.probes j.val d

def probeInput (hq : 0 < q) : Probe.Input :=
  ⟨n,m,q,hq,s.valid.rateGraph,directions p d q,s.x.c⟩

theorem response (q : ℕ) (j : Fin q) :
    (directions p d q * P s.valid.rateGraph) j =
      Voltages.applyP (List.finRange n) s.x.P (p.probes j.val d) := by
  rw [applyP_eq (G := s.valid.rateGraph) s.valid.equation]
  funext i
  rw [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  have sym : P s.valid.rateGraph k i = P s.valid.rateGraph i k :=
    congrFun (congrFun (symmetric s.valid.rateGraph) i) k
  rw [sym,mul_comm]
  rfl

theorem probes_eq (hq : 0 < q) :
    Probe.answer (probeInput s p d hq) = Metered.samples q (sample s p d) := by
  apply congrArg (Dense.Table.mk m q)
  ext e j
  change |s.x.w e * ((directions p d q * P s.valid.rateGraph) j (src e) -
    (directions p d q * P s.valid.rateGraph) j (dst e)) / (s.x.c e + s.x.c e)| =
    sample s p d e j.val
  rw [response s p d q j, sample, Sketch.sample, Sketch.signed, mag_eq_abs, div_eq_mul_inv,
    two_mul, mul_comm]

theorem samples_time (hq : 0 < q)
    (hw : Cslib.WordRAM.logWidth 10 (Probe.size (probeInput s p d hq)) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (Probe.program.program 16)
      (.initList (.inl 0) (Probe.enc.encode (probeInput s p d hq)))
      (Dense.tableEnc.encode (Metered.samples q (sample s p d))) j ∧
      j ≤ Probe.time n m q+1 := by
  rw [← probes_eq s p d hq]
  exact Probe.execute _ hw

end
end UniformCut.Tape

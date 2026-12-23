import Algorithms.Graph.Electrical.Power.Work
import Applications.Cut.Uniform.Trials.Theory.Tape
import Applications.Cut.Uniform.Network.Theory.Electrical

/-! Exact first-hit implementation on the supplied walk rates. This
version pays cubic setup once, then a quadratic price per reached solve. -/
namespace UniformCut.Tape
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open CutCertificate RealCut Observed GraphAlgorithms.Electrical

noncomputable section
variable {n m w : ℕ} {D : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}
  (s : Plan G) (p : Experiment D (Fin n)) (d : D)

theorem power_eq (x : Vec n) (i : ℕ) :
    Power.iter s.valid.rateGraph x i = power s x i := by
  induction i with
  | zero =>
    funext j
    simp [Power.iter,Power.center,power,mean,total_finRange]
  | succ i ih =>
    rw [Power.iter,ih,power,applyP_eq (G := s.valid.rateGraph) s.valid.equation]

theorem hit_iff (i : ℕ) :
    Power.hit s.valid.rateGraph (p.start d) i ↔ Hit s p d i := by
  rw [Power.hit,Power.Good,power_eq,Hit]
  simp only [Spectral.dot,Spectral.form,total_finRange,GraphAlgorithms.Graph.energy_eq,
    Valid.rateGraph,sq,dotProduct]

abbrev request := (GraphAlgorithms.LapMatrix.Request.mk n m s.valid.rateGraph (p.start d),p.steps)

def used : ℕ := by
  classical
  exact if h : Found s p d then (hitIndex h).val+1 else p.steps

theorem used_eq :
    Power.count s.valid.rateGraph (p.start d) p.steps = used s p d := by
  classical
  unfold Power.count Power.found used hitIndex Found
  simp only [hit_iff s p d]

open Classical in
theorem first_time (hw : Cslib.WordRAM.logWidth 10 (Power.size (request s p d)) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (Power.program.program 14)
      (.initList (.inl 0) (Power.inputEnc.encode (request s p d)))
      (Power.outputEnc.encode (List.ofFn (power s (p.start d) (used s p d)),
        if Found s p d then 1 else 0,used s p d)) j ∧
      j ≤ Power.time n m (used s p d)+1 := by
  have time := Power.execute (request s p d) hw
  have same : Power.found s.valid.rateGraph (p.start d) p.steps ↔ Found s p d := by
    simp only [Power.found,Found,hit_iff s p d]
  simpa only [Power.budget,Power.result,request,Power.flag,same,used_eq s p d,power_eq] using time

end
end UniformCut.Tape

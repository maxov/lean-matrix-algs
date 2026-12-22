module
public import Algorithms.Machine.Randomness.Sampling.Weighted.Program

/-! Machine law for weighted sampling with a finite budget. Every run
halts and exposes its optional result. The subprobabilities of accepted
answers converge to their target masses as the prefix length grows. -/
@[expose] public section
namespace RAMLib.Weighted
open Cslib GenericRAM GenericRAM.Algebraic RAMLib.Algebraic RAMLib.Random Filter Topology
noncomputable section
variable {d w b : ℕ} (src : Words.Source) (v : Fin d → ℝ) (nn : ∀ i, 0 ≤ v i)
    (pos : 0 < ∑ i, v i)

def experiment (d w b : ℕ) := Words.run src w (2+d) 1 b

def answer (b : ℕ) (cfg : WordRAM.RandCfg 11) :=
  (weighted v nn pos).certify (Words.observe (2+d) 1 b cfg 0)

def Fits (d w b : ℕ) := 2+d+1 < 2^w ∧ 2^b < 2^w ∧ program.size < 2^w

theorem runs (h : Fits d w b) :
    let m := experiment src d w b
    m.IsQueryBounded (Words.calls src b) ∧ OracleComp.QueriesSatisfy (· = Words.bound src b) m ∧
    ∀ cfg ∈ m.support, ∃ t j, cfg = .halted 0 t ∧
      ExecutesSlice (M := real) w (program.program 10)
        ⟨0,Words.shared (front v (2^b)) t⟩
        (Sampler.output.encode ((answer v nn pos b cfg).map Fin.val)) j ∧
      Words.time src 1 b + j ≤ Words.time src 1 b + (16*d+29) := by
  obtain ⟨calls,a,halt,_⟩ := Words.supply src (p := 2+d) (n := 1) h.1 h.2.1
  refine ⟨by simpa only [experiment,Words.queries,mul_one] using calls,a,?_⟩
  intro cfg hc
  obtain ⟨t,rfl,done⟩ := halt cfg hc
  have sep : (front v (2^b)).length ≤ 2+d := by simp [front]; omega
  obtain ⟨j,run,le⟩ := execute v nn pos (Words.words (2+d) 1 b t 0)
    (Words.front_slice _ _) rfl (Words.buffer_at sep done 0) h.1 h.2.1 h.2.2
  exact ⟨t,j,rfl,run,Nat.add_le_add_left le _⟩

def probability (w b : ℕ) (y : Option (Fin d)) :=
  (experiment src d w b).expectReal (fun cfg => if answer v nn pos b cfg = y then (1:ℝ) else 0)

theorem law (h : Fits d w b) (y : Option (Fin d)) :
    probability src v nn pos w b y = mass ((weighted v nn pos).sample (b := b)) y := by
  let P := weighted v nn pos
  let f (x : Words.Buffer 1 b) := if P.certify (x 0) = y then (1:ℝ) else 0
  have law := Words.payoff src (p := 2+d) (n := 1) h.1 h.2.1 f
  rw [Partition.sampler_law]
  refine law.trans ?_
  let e : Words.Buffer 1 b ≃ Fin (2^b) :=
    ⟨fun x => x 0, fun j _ => j,fun x => funext (fun i => congrArg x (Subsingleton.elim _ _)),fun _ => rfl⟩
  exact mean_equiv e (fun _ => rfl)

theorem exhaustion (h : Fits d w b) :
    probability src v nn pos w b none ≤ d * (2/(2:ℝ)^b) := by
  rw [law src v nn pos h]
  simpa using (weighted v nn pos).exhausted b

theorem exact_law (width : ℕ → ℕ) (fit : ∀ b, Fits d (width b) b) (i : Fin d) :
    Tendsto (fun b => probability src v nn pos (width b) b (some i)) atTop
      (𝓝 (v i / ∑ j, v j)) := by
  have target := (weighted v nn pos).exact_law i
  rw [weighted_width] at target
  exact target.congr (fun b => (law src v nn pos (fit b) (some i)).symm)

end
end RAMLib.Weighted

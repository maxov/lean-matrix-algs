import Algorithms.Cut.Uniform.Trials.Theory.FreshGrid
import Algorithms.Foundations.Probability.Quantized

/-! Replace a categorical draw over the entire probe buffer with
independent scalar searches. The same accuracy suffices at every
interior endpoint, including those in the tails. -/
noncomputable section
namespace UniformCut.Grid.Coordinates
open Work Observed MeasureTheory ProbabilityTheory RAMLib.Random
variable {n m r : ℕ}

def width (r : ℕ) := 59*r+5
abbrev Word (r : ℕ) := Fin (2^width r)
abbrev Batch (n r : ℕ) (α : Type) := (Fin n → α) × (Fin (72*r) → Fin n → α)
def offset (r : ℕ) : ℤ := 2^(54*r+1)
def step (n m r : ℕ) :=
  mesh (List.finRange n) (Tape.accuracy (List.finRange n) (List.finRange m) (tolerance r))

def observe (n m r : ℕ) : ℝ → Digit r :=
  Quantized.code (Nat.two_pow_pos _) (offset r) (step n m r)

def encode (m r : ℕ) (z : Draw (Fin n)) : Batch n r (Digit r) :=
  (observe n m r ∘ z.1,fun j => observe n m r ∘ z.2 j.val)

def decode (m : ℕ) (t : Batch n r (Digit r)) : Draw (Fin n) :=
  Grid.decode (List.finRange n) (72*r) (Tape.accuracy (List.finRange n) (List.finRange m) (tolerance r))
    (unpack (r := r) ∘ t.1,fun j => unpack (r := r) ∘ t.2 j)

theorem recover {x : ℝ} (small : |(⌊x / step n m r⌋ : ℝ)| ≤ 2^(54*r+1)) :
    unpack (r := r) (observe n m r x) = ⌊x / step n m r⌋ := by
  let z := ⌊x / step n m r⌋
  have h : |z| ≤ offset r := by unfold z offset; exact_mod_cast small
  rw [abs_le] at h
  have high : ((2^(54*r+3):ℕ):ℤ) = offset r * 4 := by
    unfold offset
    push_cast
    rw [show 54*r+3 = 54*r+1+2 by omega,pow_add]
    norm_num
  have pos : 0 < offset r := by unfold offset; positivity
  change ((Quantized.clamp (Nat.two_pow_pos (54*r+3)) (offset r) z).val : ℤ) - offset r = z
  rw [Quantized.clamp_val _ _ (by omega) (by omega),add_sub_cancel_right]

theorem read_back (z : Draw (Fin n))
    (small : SmallCodes (List.finRange n) (List.finRange m) r 1 (fun _ => z)) :
    decode (r := r) m (encode m r z) = rounded m r z := by
  obtain ⟨first,rest⟩ := small 0 (by decide)
  unfold decode rounded snap
  apply congrArg (Grid.decode _ _ _)
  exact Prod.ext (funext fun i => recover (n := n) (m := m) (r := r) (x := z.1 i) (first i))
    (funext fun j => funext fun i =>
      recover (n := n) (m := m) (r := r) (x := z.2 j.val i) (rest j i))

def Approx (μ : Measure ℝ) (r : ℕ) (f : ℝ → ℝ) :=
  ∀ x, |f x - μ.real (Set.Iio x)| ≤ 1/(2:ℝ)^width r

def scalar (n m r : ℕ) (f : ℝ → ℝ) : Word r → Digit r :=
  InverseCDF.draw (Nat.two_pow_pos _) (f ∘ Quantized.boundary (offset r) (step n m r))

theorem scalar_law (pos : 0 < step n m r) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (h : Approx μ r f) :
    Covers (scalar n m r f) (Observation.prob μ (observe n m r)) (1/cap r) := by
  have bound := Quantized.covers (Nat.two_pow_pos (54*r+3)) (offset r) (step n m r) μ
    (Nat.two_pow_pos (width r)) pos (by positivity : 0 ≤ 1/(2:ℝ)^width r) h
  have eq : ((2^(54*r+3):ℕ):ℝ) * (2*(1/(2:ℝ)^width r) + 2/((2^width r:ℕ):ℝ)) = 1/cap r := by
    push_cast
    rw [width,cap,show 59*r+5 = (54*r+3)+5*r+2 by omega,pow_add,pow_add]
    field_simp
    ring
  rw [eq] at bound
  exact bound

end UniformCut.Grid.Coordinates

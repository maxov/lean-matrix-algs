import Algorithms.Cut.Uniform.Complexity.Theory.Complete
import Algorithms.Foundations.Probability.Observation

/-! A finite-bit reference law for the rounded Gaussian and Cauchy tape.
The sampler uses exact bin probabilities. No efficient evaluation of
these probabilities on the algebraic RAM is asserted. -/
noncomputable section
namespace UniformCut.Grid
open Observed Work RAMLib.Random
variable {n m r L N : ℕ}

abbrev Digit (r : ℕ) := Fin (2^(54*r+3))
abbrev Buffer (n r L : ℕ) :=
  Fin L → (Fin n → Digit r) × (Fin (72*r) → Fin n → Digit r)

def pack (r : ℕ) (z : ℤ) : Digit r :=
  ⟨(z + 2^(54*r+1)).toNat % 2^(54*r+3),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def unpack (i : Digit r) : ℤ := i.val - 2^(54*r+1)

theorem unpack_pack {z : ℤ} (small : |(z:ℝ)| ≤ 2^(54*r+1)) : unpack (pack r z) = z := by
  have h : |z| ≤ (2:ℤ)^(54*r+1) := by exact_mod_cast small
  rw [abs_le] at h
  have b : 2^(54*r+3) = (2:ℕ)^(54*r+1)*4 := by
    rw [show 54*r+3 = 54*r+1+2 by omega,pow_add]; rfl
  have fit : (z + 2^(54*r+1)).toNat < 2^(54*r+3) := by
    rw [b]
    have eq : (2:ℤ)^(54*r+1) = ((2^(54*r+1):ℕ):ℤ) := by push_cast; rfl
    have := Nat.two_pow_pos (54*r+1)
    omega
  simp only [pack,unpack,Nat.mod_eq_of_lt fit,Int.toNat_of_nonneg
    (show 0 ≤ z + 2^(54*r+1) by omega),add_sub_cancel_right]

def observe (m r L : ℕ) (z : ℕ → Draw (Fin n)) : Buffer n r L := fun k =>
  let ε := Tape.accuracy (List.finRange n) (List.finRange m) (tolerance r)
  let c := encode (List.finRange n) (72*r) ε (z k)
  (fun i => pack r (c.1 i),fun j i => pack r (c.2 j i))

def read (m : ℕ) (a : Buffer n r L) (k : ℕ) : Draw (Fin n) :=
  if h : k < L then
    let u := a ⟨k,h⟩
    decode (List.finRange n) (72*r) (Tape.accuracy (List.finRange n) (List.finRange m) (tolerance r))
      (fun i => unpack (r := r) (u.1 i),fun j i => unpack (r := r) (u.2 j i))
  else (fun _ => 0,fun _ _ => 0)

theorem observe_measurable (i : Buffer n r L) :
    MeasurableSet {z | observe m r L z = i} := by
  let ε := Tape.accuracy (List.finRange n) (List.finRange m) (tolerance r)
  let f := fun (z : ℕ → Draw (Fin n)) (k : Fin L) =>
    encode (List.finRange n) (72*r) ε (z k)
  have hf : Measurable f := Measurable.of_eval fun k =>
    (measurable_encode ..).comp (measurable_pi_apply k.val)
  let g := fun (a : Fin L → Code (Fin n) (72*r)) =>
    decide ((fun k => (fun i => pack r ((a k).1 i),fun j i => pack r ((a k).2 j i))) = i)
  simpa only [Set.preimage,Function.comp_apply,g,decide_eq_true_eq,Set.mem_singleton_iff]
    using! ((measurable_of_countable g).comp hf) (measurableSet_singleton true)

def bitCount (n r L a : ℕ) := (54*r+3) * n * (1+72*r) * L + a + 1

theorem buffer_card (n r L : ℕ) :
    Fintype.card (Buffer n r L) = 2^((54*r+3)*n*(1+72*r)*L) := by
  simp only [Buffer,Digit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
  congr 1
  ring

def sample (n m r L a : ℕ) (b : Bits (bitCount n r L a)) :=
  read m (r := r) (L := L) (Observation.sample (tapeLaw (drawLaw (Fin n) Cauchy.law))
    (observe m r L) observe_measurable b)

theorem read_snap {z : ℕ → Draw (Fin n)} (small : SmallCodes (List.finRange n) (List.finRange m) r N z)
    (cap : N ≤ L) {k : ℕ} (hk : k < N) :
    let ε := Tape.accuracy (List.finRange n) (List.finRange m) (tolerance r)
    snap (List.finRange n) (72*r) ε (read m (r := r) (L := L) (observe m r L z) k) =
      snap (List.finRange n) (72*r) ε (z k) := by
  intro ε
  have ok := small k hk
  let c := encode (List.finRange n) (72*r) ε (z k)
  have eq : read m (r := r) (L := L) (observe m r L z) k = decode (List.finRange n) (72*r) ε c := by
    rw [read,dite_eq_left (hk.trans_le cap)]
    apply congrArg (decode (List.finRange n) (72*r) ε)
    exact Prod.ext (funext fun i => unpack_pack (ok.1 i))
      (funext fun j => funext fun i => unpack_pack (ok.2 j i))
  rw [eq]
  by_cases zero : mesh (List.finRange n) ε = 0
  · simp [snap,decode,zero]
  have same : encode (List.finRange n) (72*r) ε (decode (List.finRange n) (72*r) ε c) = c := by
    ext <;> simp [encode,decode,mul_div_cancel_right₀ _ zero]
  exact congrArg (decode (List.finRange n) (72*r) ε) same

theorem sample_risk (n m r L a : ℕ) (ok : (ℕ → Draw (Fin n)) → Prop) :
    mean (fun b => miss (ok (sample n m r L a b))) ≤
      (tapeLaw (drawLaw (Fin n) Cauchy.law)).real
        {z | ¬ ok (read m (r := r) (L := L) (observe m r L z))} + 1 / 2^a := by
  refine (Observation.risk _ _ (observe_measurable (m := m) (n := n) (r := r) (L := L))
    _ (fun u => ok (read m (r := r) (L := L) u))).trans ?_
  apply add_le_add_right
  rw [buffer_card,bitCount,Nat.cast_pow,Nat.cast_ofNat,pow_succ,pow_add]
  exact le_of_eq (by field_simp)

end UniformCut.Grid

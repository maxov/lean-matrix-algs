import Applications.Cut.Uniform.SparseTests.RAM.Distribution
import Applications.Cut.Uniform.SparseTests.RAM.FastWork
import Applications.Cut.Uniform.Sweep.FirstReplay

/-! The same live weights determine the distribution, the prices of
the chosen plan and the result of either postprocessing branch. -/
namespace UniformCut.Game
open Sides RealCut Observed SparseTests SparseTests.RAM Work
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n m q w : ℕ} {T L : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}
  {test : Fin q → Side ℝ (List.finRange n)} {ls : List L}
  {owner : L → Fin n → Option (Fin q)}

abbrev State (n m q : ℕ) (T : Type) := MatchTurn.State (List.finRange n) (Fin m) (Fin q) T

def volume (n m q z d c : ℕ) :=
  let r := 72 * precision n d c
  n+(m+q)+m+z+r+m*r+1

variable (B : Tape.Engine G (Fin m ⊕ Fin q) T)
  (lay : Layout (List.finRange n) (List.finRange q) test ls owner)
  (bj : B.js = RealCut.tests (List.finRange m) (List.finRange q))
  (bq : B.q = Persistent.tests (List.finRange n) (List.finRange m) src dst B.u test)
  (bb : B.base = uniform (List.finRange m))

local notation "xs" => entries (List.finRange m) src dst ls owner

include lay bj bq bb in
theorem quotation (s : State n m q T) (d c : ℕ)
    (wide : Cslib.WordRAM.logWidth 10 (volume n m q (xs).length d c) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (priceFromWeights.program 21)
      (.initList (.inl 0) (vectorEnc.encode (List.ofFn (pack s.w)) ++ (stream xs B.u).raw))
      (vectorEnc.encode (List.ofFn (B.plan s).lam)) j ∧
      j ≤ 18*(m+q)+13*m+48*(xs).length+71 := by
  have small : Cslib.WordRAM.logWidth 8 (volume n m q (xs).length d c) ≤ w :=
    (Nat.mul_le_mul_right _ (show 8 ≤ 10 by decide)).trans wide
  have ⟨hw,fit⟩ := space_of_width small
  dsimp only [volume] at fit
  obtain ⟨t,⟨j,le,run⟩,out⟩ := price_from_weights (x := pack s.w) (a := stream xs B.u)
    rfl (initial_slice _) hw (by unfold last dest cols rows; omega)
  have norm : Vector.normalized (pack s.w) = pack (MatchTurn.distribution B s) := by
    rw [pack_normalized]
    unfold MatchTurn.distribution
    rw [bj]
  rw [norm,price_eq,MatchTurn.price_match B lay bj bq bb s] at out
  exact ⟨_,out.halt run ((by decide : priceFromWeights.size < 2^8).trans_le
    (Nat.pow_le_pow_right (by decide) hw)),by omega⟩

def caps (s : State n m q T) : GraphAlgorithms.Graph n m :=
  ⟨src,dst,(B.plan s).x.c,fun e => ((B.plan s).valid.capPos e).le⟩

variable (s : State n m q T) (d c : ℕ) (τ : ℝ) (z : Draw (Fin n))
local notation "p" => MatchTurn.experiment (Fin n) (List.length (List.finRange n)) d c τ

theorem hit_time (density : m ≤ n^2) (hit : Tape.Found (B.plan s) p z)
    {a : T} {rest : List T} (queue : s.labels = a::rest)
    (wide : Cslib.WordRAM.logWidth 10 (n+m) ≤ w) :
    let f := Tape.power (B.plan s) ((p).start z) ((Tape.hitIndex hit).val+1)
    ∃ j, ExecutesSlice (M := real) w (GraphAlgorithms.Sweep.ordered.program 19)
      (.initList (.inl 0) (GraphAlgorithms.Sweep.orderedEnc.encode
        (GraphAlgorithms.Sweep.request (caps B s) f,RealCut.factor (List.finRange n))))
      (vectorEnc.encode (List.ofFn (GraphAlgorithms.Cut.indicator
        (B.turn p s z).X.val.toFinset))) j ∧
      j ≤ 109*n+41*m+19*(n*Nat.log 2 n)+62 := by
  rw [B.turn_hit p queue hit]
  dsimp only
  rw [Tape.swept_eq B.n (B.plan s) p z hit (by simpa)]
  have hn := B.n
  rw [List.length_finRange] at hn
  exact FirstOrder.slow_time (G := caps B s) (by omega) density wide

include lay bq in
theorem miss_time (miss : ¬ Tape.Found (B.plan s) p z)
    {a : T} {rest : List T} (queue : s.labels = a::rest)
    (wide : Cslib.WordRAM.logWidth 10 (volume n m q (xs).length d c) ≤ w) :
    let data := measured xs B.u B.K s.w (Tape.sample (B.plan s) p z) (List.finRange n).length d c
    ∃ j, ExecutesSlice (M := real) w (fast.program 21)
      (.initList (.inl 0) (batchEnc.encode data))
      (vectorEnc.encode (List.ofFn (pack (B.turn p s z).w))) j ∧
      j ≤ 27*(m+q)+49*m+62*(xs).length+59*medianCost n m d c+131 := by
  have eq := (MatchTurn.fast_match B lay bq d c τ s z rest).2
  rw [B.turn_miss p queue miss,← eq]
  have time := measured_time xs B.u B.K s.w (Tape.sample (B.plan s) p z) (List.finRange n).length d c
    (w := w) (by
      apply le_trans _ wide
      unfold Cslib.WordRAM.logWidth
      apply Nat.mul_le_mul (by decide : 9 ≤ 10)
      apply Nat.add_le_add_right
      apply Nat.log_mono_right
      simp only [volume,measured,Batch.size,List.length_finRange]
      omega)
  simpa only [List.length_finRange] using time

end
end UniformCut.Game

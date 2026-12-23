import Algorithms.Laplacian.Resistance.Tolerances
import Algorithms.Laplacian.Resistance.NearLinear

/-! The graph and two field tolerances suffice for a reusable resistance
sketch. The caller supplies neither integer precision parameters nor a
power-of-two accuracy. All arithmetic runs on the same machine. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request.Tolerances
open MatrixAlgorithms RAMLib Elim Online Online.Flat
variable {n m r i w c : ℕ} {G : Graph n m} {ε δ : ℝ}

/-- Direct query-cost and storage parameter in terms of the requested
field tolerances. The logarithm depends only on the number of vertex
pairs and the inverse failure probability. -/
theorem count_bound (n m : ℕ) (he : 0 < ε) (small : ε ≤ 1) (δ : ℝ) :
    ((dims n m 5 ε δ).count : ℝ) ≤
      512 * ((1 + Nat.clog 2 (n^2) + exponent (5/δ) : ℕ) : ℝ) / ε^2 := by
  let d := dims n m 5 ε δ
  have y : (d.Y : ℝ) ≤ 2*(1/ε) := (upper ((one_le_div he).mpr small)).le
  have l : levels (n^2) d.K = 1 + Nat.clog 2 (n^2) + exponent (5/δ) := by
    simp [levels,d,dims,round,Nat.clog_pow]
  change ((128 * levels (n^2) d.K * d.Y^2 : ℕ) : ℝ) ≤ _
  rw [← l,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 128 * (levels (n^2) d.K : ℝ) * (2*(1/ε))^2 := by gcongr
    _ = _ := by ring

theorem rounded {x : ℝ} (hd : 0 < δ) : x / round (x/δ) ≤ δ := by
  have pos : (0:ℝ) < round (x/δ) := by exact_mod_cast round_pos _
  rw [div_le_iff₀ pos,mul_comm]
  exact (div_le_iff₀ hd).mp (lower _)

def build (D : Driver r) (c : ℕ) := D.withSetup (setup D.room c)

/-- Front end shared by estimators with a reference failure bound c/K. -/
theorem from_reference {family : Dimensions → Flat.Block 32} (D : Driver r)
    (sim : D.Compiled family i) (G : Graph n m) (ret : Fin 32) (P : Exit 32 → Prop)
    (fuel : ℕ) (he : 0 < ε) (hd : 0 < δ)
    (hn : n < 2^w) (cap : COO.width m+2 < 2^w)
    (hk : round (c/δ) < 2^w) (hy : round (1/ε) < 2^w)
    (srcFit : (family (dims n m c ε δ)).size < 2^w)
    (wide : Parameters.width (dims n m c ε δ).size i ≤ w)
    (fit : (build D c).size < 2^w) (two : 2^1 < 2^w)
    (reference : let d := dims n m c ε δ
      (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
        (0,initialState 32 (request G d.K d.Y)) ≤ c / d.K) :
    CheckedOn ((build D c).program (D.out ret)) w
      (Driver.runtime (dims n m c ε δ) i fuel (cost c ε δ)) (input G ε δ)
      (observe D.enough P) δ :=
  D.correctFrom (dims n m c ε δ) G ret P fuel sim (input_fits G hn cap)
    (setup_spec G D.room c he hd hn cap hk hy) srcFit wide fit two
    (reference.trans (rounded hd))

theorem from_reference_cached {literals : ℕ} {family : Dimensions → Flat.Block 32}
    (D : Driver r) (sim : D.Cached family i literals) (G : Graph n m) (ret : Fin 32)
    (P : Exit 32 → Prop) (fuel : ℕ) (he : 0 < ε) (hd : 0 < δ)
    (hn : n < 2^w) (cap : COO.width m+2 < 2^w)
    (hk : round (c/δ) < 2^w) (hy : round (1/ε) < 2^w)
    (srcFit : (family (dims n m c ε δ)).size < 2^w)
    (wide : Parameters.width (dims n m c ε δ).size i ≤ w)
    (fit : (build D c).size < 2^w) (two : 2^1 < 2^w)
    (reference : let d := dims n m c ε δ
      (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
        (0,initialState 32 (request G d.K d.Y)) ≤ c / d.K) :
    CheckedOn ((build D c).program (D.out ret)) w
      (Driver.cachedTime (dims n m c ε δ) i literals fuel (cost c ε δ)) (input G ε δ)
      (observe D.enough P) δ :=
  D.correctFromCached (dims n m c ε δ) G ret P fuel sim (input_fits G hn cap)
    (setup_spec G D.room c he hd hn cap hk hy) srcFit wide fit two
    (reference.trans (rounded hd))

theorem clock_bound (n m W i : ℕ) (ε δ : ℝ) :
    let d := dims n m 5 ε δ
    Driver.runtime d i (d.fuel W) (cost 5 ε δ) + 9 ≤
      cost 5 ε δ + Parameters.time d.size i * (83000000000 * Resident.workload n m d.K d.Y W) := by
  intro d
  change _ ≤ cost 5 ε δ + Parameters.time d.size i * (83000000000 * Resident.workload d.n d.m d.K d.Y W)
  have h := Resident.clock_bound i d W (round_pos _)
  unfold Driver.clock at h
  unfold Driver.runtime
  omega

/-- The same fixed preprocessor handles every graph and pair of real
tolerances. On success, queries satisfy the requested relative error ε
simultaneously. Each call to `Resident.run` preserves this guarantee. -/
theorem verified : ∃ (r : ℕ) (le : 32 ≤ r) (prog : Program r) (k i : ℕ),
    ∀ {n m : ℕ} (G : Graph n m) (h : G.PositiveConnected) (ε δ : ℝ),
      0 < ε → 0 < δ →
      let d := dims n m 5 ε δ
      let w := Parameters.width d.size k
      ∃ T, CheckedOn prog w T (input G ε δ)
        (fun x => x.1 = x.2.regs (Resident.bank le 23) ∧ Resident.Ready le h d.count w ε x.2) δ ∧
        T+9 ≤ cost 5 ε δ + Parameters.time d.size i *
          (83000000000 * Resident.workload n m d.K d.Y (spread G)) ∧
        d.count ≤ 256*levels (m+n) d.K*d.Y^2 ∧
        BitBudget prog w (input G ε δ) d := by
  obtain ⟨r,i,S,impl⟩ := Stages.compile
  let D := S.driver
  obtain ⟨k,room⟩ := Dimensions.rooms_for (build D 5).size i
  refine ⟨r,D.enough,(build D 5).program (D.out 23),k,i,?_⟩
  intro n m G h ε δ he hd
  let d := dims n m 5 ε δ
  let w := Parameters.width d.size k
  obtain ⟨wide,pc,fit,hw,small⟩ := room d
  obtain ⟨space,_,two⟩ := allocation le_rfl hw
  have cap := space.large
  have pos := Nat.two_pow_pos (factorWidth d.n d.m d.K)
  unfold batchEnd batchBase tapeBase at cap
  change d.n+d.m+d.K+d.Y < 2^Parameters.width d.size k at small
  have hn : d.n < 2^w := by unfold w; omega
  have hy : d.Y < 2^w := by unfold w; omega
  have hk : d.K < 2^w := by unfold w; omega
  have fit' : COO.width d.m+2 < 2^w := by unfold w; omega
  have ref := d.reference G h (round_pos _) (round_pos _) (spread_bound G) space hy fit two
  have risk : (Trial.check d.build 23 (returned h d.count w d.tolerance) 0).risk
      (Source.coin w two) (d.fuel (spread G)) (0,initialState 32 (request G d.K d.Y)) ≤
      ((5:ℕ):ℝ)/d.K := by simpa using ref
  have bound := from_reference (c := 5) D (S.compiled impl) G 23 (returned h d.count w d.tolerance)
    (d.fuel (spread G)) he hd hn fit' hk hy fit wide pc two risk
  have rows := Resident.count_bounds n m d.K (Y := d.Y) (round_pos _)
  exact ⟨_,bound.mono (Resident.usable rows.1 (rounded he)) le_rfl,
    clock_bound n m (spread G) i ε δ,rows.2,
    fun q => S.limit d G impl (round_pos _) (setup_spec G D.room 5 he hd hn fit' hk hy)
      space hy wide pc q,bitCount_le ..⟩

end GraphAlgorithms.Graph.Resistance.Request.Tolerances

import Algorithms.Laplacian.Sparsification.General
import Algorithms.Laplacian.Sparsification.Work

/-! Compile the general sparsifier once for all graphs. The size parameters
are obtained from memory. The spread is used only for the proof of the
deadline and of the address width. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine.General
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated
open Resistance Augmentation
variable {n m k K Y w r q : ℕ} {G : Graph n m} {ε W : ℝ}
open RAMLib.Parameters (Word)
variable (d : Dimensions)

private def extra :=
  4 + (extend 0 0 0).size + projection.size + d.body.size + (factor d.n d.m d.Y +
    (Augmentation.start d.m + COO.width d.m) + (bound d.scores d.m d.requested + COO.width d.requested))

private theorem extra_poly : Growth.Polynomial Dimensions.size extra := by
  obtain ⟨hn,hm,_,hy⟩ := Dimensions.args
  have hs := Dimensions.scores_word
  have hj := Dimensions.requested_word
  unfold extra
  apply ((Growth.Polynomial.const _).add Dimensions.code_poly).add
  apply Parameters.Word.poly (E := Dimensions.bank)
  unfold factor Augmentation.start bound output firstTicket COO.width COO.height COO.weights COO.columns
  parameter_arith

private theorem space {d : Dimensions} (inner : (expanded d).Space w W)
    (hw : extra (expanded d) < 2^w) : Space d w W := by
  have fit := program_size d
  have weight : factor d.n d.m d.Y ≤ factor (expanded d).n (expanded d).m (expanded d).Y := by
    simp only [factor,expanded]
    gcongr <;> omega
  have start : Augmentation.start d.m ≤ Augmentation.start (expanded d).m := by
    simp only [Augmentation.start,COO.width,COO.height,COO.weights,COO.columns,expanded]
    omega
  unfold extra at hw
  refine ⟨by omega,by omega,?_,inner,?_⟩
  · change Augmentation.start d.m + COO.width (expanded d).m < 2^w
    omega
  unfold last
  omega

def scale (G : Graph n m) (Y : ℕ) := factor n m Y * Request.spread G

def Correct (code : Flat.Program r) (w T : ℕ) (G : Graph n m) (K Y : ℕ) (ε : ℝ) :=
  Request.Checked code w T G K Y (Result G (draws (n+1) (m+n) K (2*Y)) w ε) (7/K)

theorem sized_reference (length i : ℕ) : ∃ D,
    ∀ {n m K Y : ℕ} (G : Graph n m) (ε : ℝ), 0 < K → 0 < ε → ε ≤ 1 → 1/ε ≤ Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      let W := scale G Y
      let w := Parameters.width ((expanded d).scale W) D
      n < 2^w ∧ K < 2^w ∧ Y < 2^w ∧ COO.width m+2 < 2^w ∧ (program d).size < 2^w ∧
      Parameters.width d.size i ≤ w ∧ length < 2^w ∧ ∃ two : 2^1 < 2^w,
        (Trial.check (program d) 21 (Result G (expanded d).requested w ε) 0).risk
          (Source.coin w two) (fuel d W) (0,initialState 32 (request G K Y)) ≤ 7/K := by
  obtain ⟨D,rooms⟩ := Dimensions.rooms_with length i extra_poly
  refine ⟨D,?_⟩
  intro n m K Y G ε hk he small inv
  let d : Dimensions := ⟨n,m,K,Y⟩
  let W := scale G Y
  let w := Parameters.width ((expanded d).scale W) D
  obtain ⟨wide,pc,hw,inner⟩ := rooms (expanded d) W
  have sp : Space d w W := space inner hw
  have enough : Parameters.width d.size i ≤ w := by
    apply le_trans _ wide
    have h : d.size ≤ (expanded d).size := by
      simp only [Dimensions.size,Request.Dimensions.size,expanded]
      omega
    unfold Parameters.width
    simp only [Nat.log2_eq_log_two]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_monotone h))

  have hy : 0 < Y := by exact_mod_cast (div_pos one_pos he).trans_le inv
  have ratio (hn : 0 < d.n) :
      ∀ e, (augment G Y).weight e ≤ (W:ℝ) * (augment G Y).unitWeight :=
    Augmentation.spread G hn hy (W := Request.spread G)
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)) (Request.spread_bound G)
  have acc : d.Y < 2^w := by
    have : 2*d.Y < 2^w := sp.inner.accuracy
    omega
  have cap : COO.width d.m+2 < 2^w := lt_of_le_of_lt (Nat.le_add_right ..) sp.room
  have two : 2^1 < 2^w := sp.inner.small.1
  exact ⟨Nat.lt_of_succ_lt sp.inner.small.2.1,sp.inner.confidence,acc,cap,sp.fit,enough,pc,two,
    reference d G sp hk hy he small inv ratio two⟩

/-- A single instruction list for every finite graph. The intensity of
the anchor star is computed internally and no connectivity test is needed. -/
theorem verified : ∃ (r : ℕ) (code : Flat.Program r) (D i : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (ε : ℝ), 0 < K → 0 < ε → ε ≤ 1 → 1/ε ≤ Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      let W := scale G Y
      Correct code (Parameters.width ((expanded d).scale W) D) (Request.Driver.clock d i (fuel d W))
        G K Y ε := by
  obtain ⟨r,i,P,compiled⟩ := Request.Driver.compile uniform
  obtain ⟨D,ref⟩ := sized_reference P.code.size i
  refine ⟨r,P.list 21,D,i,?_⟩
  intro n m K Y G ε hk he small inv
  let d : Dimensions := ⟨n,m,K,Y⟩
  let W := scale G Y
  let w := Parameters.width ((expanded d).scale W) D
  obtain ⟨hn,key,acc,cap,src,enough,pc,two,proof⟩ := ref G ε hk he small inv
  exact Request.Driver.correct P d G 21 (Result G (expanded d).requested w ε) (fuel d W)
    compiled hn key acc cap src enough pc two proof

end GraphAlgorithms.Graph.Sparsification.Machine.General

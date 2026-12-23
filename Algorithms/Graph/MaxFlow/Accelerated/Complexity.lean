import Algorithms.Graph.MaxFlow.Accelerated.Rate
import Algorithms.Graph.MaxFlow.Fixed.Complexity

/-! Near-linear graph-only maximum flow with linear inverse-accuracy
dependence up to two logarithms. The large accuracy-independent term
includes construction of the hierarchy and the final correction. The
accuracy-dependent work uses only vertices and positive-capacity edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms RAMLib.Online
variable {n m k b L y : ℕ}

private theorem extra_bound (lo : b+1 ≤ L) (hk : k ≤ m) :
    extra n m k b y ≤ 2^12 * (L*(n+m+1)) + 4*y.log2 := by
  have byN := Nat.mul_le_mul_right n lo
  have vertices := Nat.le_mul_of_pos_left n (by omega : 0 < L)
  have edges := Nat.le_mul_of_pos_left m (by omega : 0 < L)
  simp only [extra,pageTime,stageTime,conversionTime,compactSize,ownerSize,
    COO.height,COO.weights,COO.columns,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    ← Nat.mul_assoc b n 8] at byN ⊢
  omega

private theorem table_bound (lo : b+1 ≤ L) (np : 0 < n) :
    dim n k b ≤ 128*L*(n+k) := by
  have h := Nat.mul_le_mul_right (n+k) lo
  have e := Nat.le_mul_of_pos_left (n+k) (by omega : 0 < L)
  rw [dim,page,Nat.mul_assoc 128]
  omega

def deadline (i n m k L y : ℕ) :=
  L^i + (2^562*(n+m+1)*L^51 + 2^92*(n+k)*L^9*(L+y.log2+4)^2*y)

/-- Compare the two instruction bounds after removing each program's
own additive compilation and graph costs. The ratio law is about their
accuracy-dependent bounds, without a claim about realized running times. -/
theorem accuracy_improvement (i j n m k L y : ℕ) :
    let setup := fun e : ℕ => L^e + 2^562*(n+m+1)*L^51
    (deadline i n m k L y - setup i) * (2^55*L^8*(L+y.log2+4)*y) =
      Fixed.work j n m k L y - setup j := by
  intro setup
  unfold setup deadline Fixed.work
  rw [← Nat.add_assoc,← Nat.add_assoc (L^j),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

set_option exponentiation.threshold 1024 in
theorem deadline_bound {ε : ℝ} {i a : ℕ} (lo : b+1 ≤ L) (hi : a ≤ L)
    (hn : n ≤ 2^b) (hk : k ≤ m) (np : 0 < n) (bp : 0 < b) (eq : y = Setup.inverse ε) :
    a^i + (2^560*b^51*(n+2*m+1) + extra n m k b y + work n k b y) ≤
      deadline i n m k L y := by
  let H := L+y.log2+4
  let U := L^51*(n+m+1)
  let V := L^9*(n+k)*H^2*y
  have lp : 0 < L := by omega
  have build : 2^560*b^51*(n+2*m+1) ≤ 2^561*U := by
    calc
      _ ≤ 2^560*L^51*(2*(n+m+1)) := by gcongr <;> omega
      _ = _ := by unfold U; ring
  have copy : extra n m k b y ≤ 2^12 * U + 4*V := by
    apply (extra_bound lo hk).trans
    have cover : y.log2 ≤ V := (Nat.log2_le_self _).trans
      (Nat.le_mul_of_pos_left _ (by unfold H; positivity))
    have pow : L ≤ L^51 := Nat.le_self_pow (by decide) _
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pow))
      (Nat.mul_le_mul_left _ cover)
  have recover : 2^160*L^17*(128*L*(n+k)) ≤ 2^167*U := by
    calc
      _ = 2^167*L^18*(n+k) := by ring
      _ ≤ 2^167*L^51*(n+m+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (by decide))) (by omega)
      _ = _ := by unfold U; ring
  have search : H*(2^84*L^8*y*H)*(128*L*(n+k)) = 2^91*V := by unfold V; ring
  have solve : work n k b y ≤ 2^167*U+2^91*V := by
    apply (Nat.mul_le_mul (rate_bound lo hn bp eq) (table_bound lo np)).trans
    rw [Nat.add_mul]
    exact Nat.add_le_add recover search.le
  calc
    _ ≤ L^i + (2^562*U + 2^92*V) := by
      apply Nat.add_le_add (Nat.pow_le_pow_left hi _)
      omega
    _ = _ := by
      unfold deadline U V H
      ring

/-- For each network there is a common width for all choices of terminals
and tolerance. The hidden exponent is independent of all inputs. -/
theorem near_linear : ∃ (r : ℕ) (code : Flat.Program r) (D i : ℕ),
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Network V E), ∃ w ≤ D*MaxFlow.bits G,
    ∀ (u v : V) (ε : ℝ), u ≠ v → 0 < ε → ε ≤ 1 →
    let n := Fintype.card V
    let m := Fintype.card E
    let k := Fintype.card ↥(live G.cap)
    let y := Setup.inverse ε
    ∃ T, Correct code w T G u v ε ∧
      1/ε ≤ y ∧ (y : ℝ) < 2/ε ∧
      T+9 ≤ deadline i n m k (MaxFlow.bits G) y ∧
      signCount G.autoBits n ≤ 6193152*(MaxFlow.bits G)^4*n := by
  obtain ⟨r,code,D,i,ok⟩ := verified
  refine ⟨r,code,D,i,?_⟩
  intro V E _ _ _ _ G
  obtain ⟨low,high⟩ := bits_bound G
  refine ⟨D*((Fintype.card V+Fintype.card E+2^G.autoBits).log2+1),
    Nat.mul_le_mul_left _ (by omega),?_⟩
  intro u v ε ne pos hi
  obtain ⟨good,inv,close,bound,coins⟩ := ok G u v ε ne pos hi
  have hk : Fintype.card ↥(live G.cap) ≤ Fintype.card E :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  exact ⟨_,good,inv,close,bound.trans (deadline_bound (low.trans high) high
    G.solver_input.card_bound.1 hk (Fintype.card_pos_iff.mpr ⟨u⟩) G.solver_input.pos rfl),
    coins.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)))⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated

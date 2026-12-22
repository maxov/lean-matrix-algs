import Algorithms.Laplacian.Elimination.Theory.Incidence.ScanTail
import Algorithms.Laplacian.Variants.Tickets.Radix.Factor
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Solve

/-! End-to-end cubic-logarithmic solver on radix tickets. The expectation
and tail are about the same execution, including the final halt. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Radix
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Laplacian (problem prepTime meanDraws)
noncomputable section

def solve : Block := .seq Laplacian.prepare (.seq builder Refinement.query)
def charge (n m r p d e : ℕ) := allowance n m r + 274*d + 7*e + Refinement.cost n m d p
def bound (n m k p : ℕ) :=
  let r := logCopies n k
  let d := drawLimit n m r k
  charge n m r p d (3*d)

def cubic (n m k p : ℕ) := 5000000 * (m+n+1) * levels n k ^ 3 * (1+p)

theorem charge_mono (n m r p : ℕ) {d e f g : ℕ} (h : d ≤ f) (le : e ≤ g) :
    charge n m r p d e ≤ charge n m r p f g := by
  have := cost_mono h n m p
  unfold charge
  omega

theorem bound_cubic (n m k p : ℕ) : bound n m k p ≤ cubic n m k p := by
  let h := levels n k
  let N := m+n+1
  let T := N*h^3
  let r := logCopies n k
  have hp : 0 < h := levels_pos _ _
  have nN : n ≤ N := by unfold N; omega
  have mN : m+n ≤ N := Nat.le_succ _
  have nt : N ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have lt : n * Nat.clog 2 n ≤ T :=
    Nat.mul_le_mul nN ((show Nat.clog 2 n ≤ h by unfold h levels; omega).trans
      (Nat.le_self_pow (by decide) _))
  have base : (m+n)*r + 1 ≤ 1025*(N*h^2) := by
    have b : (m+n)*r ≤ N*(1024*h^2) := Nat.mul_le_mul_right _ mN
    rw [show N*(1024*h^2) = 1024*(N*h^2) by ring] at b
    have : 0 < N*h^2 := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    omega
  have b : (m+n)*r ≤ 1025*T := by
    have : N*h^2 ≤ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
    omega
  have draws : drawLimit n m r k ≤ 8200*T := by
    refine (Nat.mul_le_mul_right h (Nat.mul_le_mul_left 8 base)).trans_eq ?_
    unfold T
    ring
  have setup : allowance n m r ≤ 200000*T := by
    unfold allowance prepTime fixed initTime Pool.Machine.fee
    rw [show (m+n)*(17+27*r) = 17*(m+n)+27*((m+n)*r) by ring]
    rw [mul_add n,show n*(10*Nat.clog 2 n+13) = 10*(n*Nat.clog 2 n)+13*n by ring]
    omega
  have step : Refinement.stepCost n m (drawLimit n m r k) ≤ 300000*T := by
    unfold Refinement.stepCost
    omega
  have it := Nat.mul_le_mul_left (4*p) step
  rw [show 4*p*(300000*T) = 1200000*(T*p) by ring] at it
  change charge n m r p (drawLimit n m r k) (3*drawLimit n m r k) ≤ 5000000*N*h^3*(1+p)
  rw [show 5000000*N*h^3*(1+p) = 5000000*T + 5000000*(T*p) by unfold T; ring]
  unfold charge Refinement.cost
  omega

variable {n m r k w : ℕ} (G : Graph n m) (b : Vec n) (p : ℕ)

def Returns (u : LapTape n m r) (w j : ℕ) (y : Vec n) : Prop :=
  ExecutesSlice (M := real) w (solve.program 17)
    (.initList (.inl 0) (request G u b p)) (vectorEnc.encode (List.ofFn y)) j

theorem solve_execute (hr : 0 < r) (u : LapTape n m r)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ w) :
    ∃ y j, Returns G b p u w j y ∧
      j ≤ charge n m r p (lapOutcome G hr u).draws (lapScans G hr u) ∧
      (Spectral G (1/2) (lapOutcome G hr u) → G.Relative b y ((2:ℝ)^p)⁻¹) := by
  let a := problem G b p
  obtain ⟨_,fit,bits⟩ := fits_scale a r hw
  have le : volume n m r ≤ scale n m r p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have low : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ w :=
    (Nat.mul_le_mul (by decide : 8 ≤ 12) (Nat.succ_le_succ (Nat.log_mono_right le))).trans hw
  obtain ⟨s,init,zero,data,count,tape,digits⟩ := prepare_spec G u b p fit
  obtain ⟨d,F,build,rep,_,sys,packed,z,cap⟩ := builder_spec (fun _ => le_rfl) hr
    zero data count tape digits low
  obtain ⟨t,query,out,_⟩ := Refinement.query_spec a F z sys packed
    ⟨room_of_cap (F := F) cap fit,bits⟩
  obtain ⟨j,steps,run⟩ := init.within.seq (build.seq (query.mono (cost_mono rep.length ..)))
  have pc : solve.size < 2^12 := by decide
  refine ⟨_,j+1,out.halt run (pc.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),?_,
    fun h => Laplacian.answer_relative G b p (Laplacian.factor_approx G rep h)⟩
  change j ≤ prepTime n + (fixed n m r + 274*(lapOutcome G hr u).draws + 7*lapScans G hr u +
    Refinement.cost n m (lapOutcome G hr u).draws p) at steps
  unfold charge allowance
  omega

private theorem mean_cost (B : Bins) (hr : 0 < r) (j : LapTape n m r → ℕ)
    (cost : ∀ u, j u ≤ charge n m r p (lapOutcome G hr u).draws (lapScans G hr u)) :
    lapTrial B G hr (fun u => (j u : ℝ)) ≤
      charge n m r p (meanDraws n m r) (meanDraws n m r) := by
  let a := charge n m r p 0 0
  let slope := 274+4*p*34
  have linear (d e : ℕ) : charge n m r p d e = a + slope*d + 7*e := by
    unfold a slope charge Refinement.cost Refinement.stepCost
    ring
  rw [linear]
  refine (lap_scan_mean B G hr (a := a) (b := slope) (c := 7)
    (Nat.cast_nonneg _) (by norm_num) ?_).trans_eq ?_
  · intro t
    exact_mod_cast (cost t).trans_eq (linear _ _)
  unfold meanDraws
  push_cast
  ring

/-- One actual random-tape program, with a simultaneous bound on energy
error and work for any precision p. No solution or preconditioner is input. -/
theorem cubic_solve (B : Bins) (hk : 0 < k)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m (logCopies n k) p) ≤ w) :
    ∃ (answer : LapTape n m (logCopies n k) → Vec n)
      (steps : LapTape n m (logCopies n k) → ℕ),
      (∀ t, Returns G b p t w (steps t) (answer t)) ∧
      lapTrial B G (logCopies_pos n k) (fun t => (steps t : ℝ)) ≤ cubic n m k p ∧
      lapTrial B G (logCopies_pos n k) (fun t => failureIndicator
        (G.Relative b (answer t) ((2:ℝ)^p)⁻¹ ∧ steps t ≤ cubic n m k p)) ≤ 3 / (k:ℝ) := by
  choose y j run le acc using fun t => solve_execute G b p (logCopies_pos n k) t hw
  have cap := bound_cubic n m k p
  refine ⟨y,j,run,(mean_cost G p B _ j le).trans ?_,?_⟩
  · have q : meanDraws n m (logCopies n k) ≤ drawLimit n m (logCopies n k) k := by
      unfold meanDraws drawLimit levels
      rw [mul_assoc 2]
      exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    exact_mod_cast (charge_mono n m (logCopies n k) p q (q.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))).trans cap
  apply lap_fast B G _ (by norm_num : (0:ℝ) < 1/2) le_rfl hk (half_copies n k)
  intro t ok fast scan
  exact ⟨acc t ok,(le t).trans ((charge_mono _ _ _ _ fast scan).trans cap)⟩

theorem cubic_le {a : ℕ} (hk : k ≤ n^a) (m p : ℕ) (hm : 0 < m) (hn : n ≤ 2*m) :
    cubic n m k p ≤ 20000000 * (1+a)^3 * m * (1+Nat.clog 2 n)^3 * (1+p) := by
  have size : m+n+1 ≤ 4*m := by omega
  unfold cubic
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ size)
    (Nat.pow_le_pow_left (levels_polynomial hk) 3))).trans_eq ?_
  ring

/-- The requested tolerance is arbitrary. For consistent demand the
relative error contract holds against every solution of the system. -/
theorem solve_epsilon (B : Bins) {η : ℝ} (he : 0 < η) {a : ℕ}
    (hk : 0 < k) (poly : k ≤ n^a) (edges : 0 < m)
    (cover : ∀ i, ∃ j, G.src j = i ∨ G.dst j = i)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m (logCopies n k) (precision η)) ≤ w) :
    let p := precision η
    let T : ℕ := 20000000 * (1+a)^3 * m * (1+Nat.clog 2 n)^3 * (1+p)
    ∃ (answer : LapTape n m (logCopies n k) → Vec n)
      (steps : LapTape n m (logCopies n k) → ℕ),
      (∀ t, Returns G b p t w (steps t) (answer t)) ∧
      lapTrial B G (logCopies_pos n k) (fun t => (steps t : ℝ)) ≤ T ∧
      lapTrial B G (logCopies_pos n k) (fun t => failureIndicator
        (G.Relative b (answer t) η ∧ steps t ≤ T)) ≤ 3 / (k:ℝ) := by
  obtain ⟨y,j,run,mean,tail⟩ := cubic_solve G b (precision η) B hk hw
  have bound := cubic_le poly m (precision η) edges (vertices_le G cover)
  refine ⟨y,j,run,mean.trans (Nat.cast_le.mpr bound),(average_mono B _ _ ?_).trans tail⟩
  intro t
  unfold failureIndicator
  split_ifs with h ok ok
  · exact le_rfl
  · exact zero_le_one
  · exact (h ⟨fun x hx => (ok.1 x hx).trans
      (mul_le_mul_of_nonneg_right (precision_le he) (Real.sqrt_nonneg _)),
      ok.2.trans bound⟩).elim
  exact le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Radix

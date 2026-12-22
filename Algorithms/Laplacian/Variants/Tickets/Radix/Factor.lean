import Algorithms.Laplacian.Variants.Tickets.Radix.Input
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Cholesky

/-! A cubic-logarithmic expected construction bound with losslessly split
exact tickets. The graph, ticket law and resulting elimination are identical
to those of the single-field solver. The inputs have distinct encodings. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Radix
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Laplacian (problem prepTime meanDraws Encodes ldlt Sandwich)
noncomputable section
variable {n m r k w : ℕ} (G : Graph n m) (hr : 0 < r) {ε : ℝ}

def program : Block := .seq Laplacian.prepare builder

def Built (u : LapTape n m r) (w j : ℕ) (F : Raw n n) : Prop :=
  ExecutesSlice (M := real) w (program.program 7)
    (.initList (.inl 0) (input G u)) (resultEnc.encode ⟨n,F⟩) j

def allowance (n m r : ℕ) := prepTime n + fixed n m r + 1
def expectedWork (n m r : ℕ) := allowance n m r + 281*meanDraws n m r

theorem execute (u : LapTape n m r) (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    ∃ F : Raw n n, ∃ j, Built G u w j F ∧ Represents (lapOutcome G hr u) F ∧
      j ≤ allowance n m r + 274*(lapOutcome G hr u).draws + 7*lapScans G hr u := by
  let a := problem G 0 0
  have bits : Cslib.WordRAM.logWidth 8 (volume a.n a.m r) ≤ w :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)).trans hw
  obtain ⟨s,init,zero,data,count,loaded,digits⟩ := prepare_spec G u 0 0 (width a r bits).2
  obtain ⟨t,F,build,rep,out,_⟩ := builder_spec (fun _ => le_rfl) hr
    zero data count loaded digits bits
  obtain ⟨j,le,exec⟩ := init.within.seq build
  have pc : program.size < 2^12 := by decide
  refine ⟨_,j+1,out.halt exec (pc.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),rep,?_⟩
  change j ≤ prepTime n + (fixed n m r + 274*(lapOutcome G hr u).draws + 7*lapScans G hr u) at le
  unfold allowance
  omega

/-- Actual executions through halt, a sparse permuted triangular matrix
on every tape, and a simultaneous spectral approximation with failure ≤ 1/k.
Both expectations include failed factorizations. -/
theorem cholesky_trial (B : Bins) (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    ∃ (f : LapTape n m r → Raw n n) (L : LapTape n m r → Schur.Mat n) (j : LapTape n m r → ℕ),
      (∀ t, Built G t w (j t) (f t) ∧ Encodes (f t) (L t)) ∧
      lapTrial B G hr (fun t => failureIndicator (Sandwich G ε (ldlt (f t) (L t)))) ≤ 1 / (k:ℝ) ∧
      lapTrial B G hr (fun t => (Schur.nnz (L t) : ℝ)) ≤ n + (meanDraws n m r : ℝ) ∧
      lapTrial B G hr (fun t => ((f t).ops.length : ℝ)) ≤ meanDraws n m r ∧
      lapTrial B G hr (fun t => (j t : ℝ)) ≤ expectedWork n m r := by
  choose f j run rep time using fun t => execute G hr t hw
  choose L enc le using fun t => Laplacian.encoded G hr (lap_path G hr t) (rep t)
  refine ⟨f,L,j,fun t => ⟨run t,enc t⟩,lap_factor_failure B G hr he half hk copies _
    (fun t good => Laplacian.matrix_bound G (enc t) (Laplacian.factor_approx G (rep t) good)),
    ?_,?_,?_⟩
  · refine (lap_mean B G hr (a := n) (b := 1) zero_le_one ?_).trans_eq ?_
    · intro t
      rw [one_mul]
      exact_mod_cast le t
    unfold meanDraws
    push_cast
    ring
  · refine (lap_mean B G hr (a := 0) (b := 1) zero_le_one ?_).trans_eq ?_
    · intro t
      rw [zero_add,one_mul]
      exact_mod_cast (rep t).length
    unfold meanDraws
    push_cast
    ring
  refine (lap_scan_mean B G hr (a := allowance n m r) (b := 274) (c := 7)
    (by norm_num) (by norm_num) ?_).trans_eq ?_
  · intro t
    exact_mod_cast time t
  unfold expectedWork meanDraws
  push_cast
  ring

theorem work_le (n m : ℕ) (hr : 0 < r) :
    expectedWork n m r ≤ 400 * (1+n+meanDraws n m r) := by
  have h := Nat.le_mul_of_pos_right (m+n) hr
  have l := Nat.mul_le_mul_right (Nat.clog 2 n) ((Nat.le_add_left n m).trans h)
  unfold expectedWork allowance prepTime fixed initTime Pool.Machine.fee meanDraws
  rw [show 2*(m+n)*r = 2*((m+n)*r) by ring]
  generalize Nat.clog 2 n = c at *
  rw [show (m+n)*(17+27*r) = (m+n)*17 + 27*((m+n)*r) by ring]
  generalize (m+n)*r = M at *
  ring_nf at l ⊢
  omega

def coefficient (a : ℕ) (ε : ℝ) := 1 + 512 * ⌈ε⁻¹⌉₊^2 * (1+a)^2

theorem cubic_work {a : ℕ} (hk : k ≤ n^a) (m : ℕ) (he : 0 < ε) :
    expectedWork n m (copiesFor n k ε) ≤
      400 * (1 + coefficient a ε * (m+n) * (1+Nat.clog 2 n)^3) := by
  refine (work_le n m (copiesFor_pos n k he)).trans (Nat.mul_le_mul_left _ ?_)
  rw [add_assoc]
  exact Nat.add_le_add_left (Laplacian.cubic_size hk m ε) _

/-- Every vertex occurs in the edge list of a connected graph on at least
two vertices. This weaker condition already suffices to absorb n into m. -/
theorem vertices_le (cover : ∀ i, ∃ j, G.src j = i ∨ G.dst j = i) : n ≤ 2*m := by
  open Finset in
    have sub : (univ : Finset (Fin n)) ⊆ univ.image G.src ∪ univ.image G.dst := by
      intro i _
      obtain ⟨j,h|h⟩ := cover i
      · exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,h⟩)
    simpa [two_mul] using (card_le_card sub).trans
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

/-- With polynomial confidence and fixed tolerance both the actual RAM
steps and matrix sparsity have cubic-logarithmic expected bounds. -/
theorem cubic_cholesky (B : Bins) (he : 0 < ε) (half : ε ≤ 1/2) {a : ℕ}
    (hk : 0 < k) (poly : k ≤ n^a) (edges : 0 < m)
    (cover : ∀ i, ∃ j, G.src j = i ∨ G.dst j = i)
    (hw : Cslib.WordRAM.logWidth 12 (volume n m (copiesFor n k ε)) ≤ w) :
    let r := copiesFor n k ε
    let T : ℕ := coefficient a ε * m * (1+Nat.clog 2 n)^3
    ∃ (f : LapTape n m r → Raw n n) (L : LapTape n m r → Schur.Mat n) (j : LapTape n m r → ℕ),
      (∀ t, Built G t w (j t) (f t) ∧ Encodes (f t) (L t)) ∧
      lapTrial B G (copiesFor_pos n k he)
        (fun t => failureIndicator (Sandwich G ε (ldlt (f t) (L t)))) ≤ 1 / (k:ℝ) ∧
      lapTrial B G (copiesFor_pos n k he) (fun t => (Schur.nnz (L t) : ℝ)) ≤ 3 * (T:ℝ) ∧
      lapTrial B G (copiesFor_pos n k he) (fun t => (j t : ℝ)) ≤ 1600 * (T:ℝ) := by
  obtain ⟨f,L,j,run,ok,nnz,_,cost⟩ :=
    cholesky_trial G (copiesFor_pos n k he) B he half hk (copiesFor_le n k he) hw
  let T : ℕ := coefficient a ε * m * (1+Nat.clog 2 n)^3
  have pos : 0 < T := by unfold T coefficient; positivity
  have v := vertices_le G cover
  have le : coefficient a ε * (m+n) * (1+Nat.clog 2 n)^3 ≤ 3*T :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (coefficient a ε)
      (by omega : m+n ≤ 3*m))).trans_eq (by unfold T; ring)
  refine ⟨f,L,j,run,ok,nnz.trans ?_,cost.trans ?_⟩
  · exact_mod_cast (Laplacian.cubic_size poly m ε).trans le
  have work := cubic_work poly m he
  exact_mod_cast (show expectedWork n m (copiesFor n k ε) ≤ 1600 * T by omega)

end
end GraphAlgorithms.Elim.Incidence.Machine.Radix

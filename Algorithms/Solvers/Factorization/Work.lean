import Algorithms.Solvers.Factorization.Operator
import Algorithms.Solvers.Preconditioning.Work

/-! The supplied factor is read on every iteration. Its quality is only
used in the error theorem. The runtime bound also applies to raw pivots. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Operator
open SparseFactor (Raw family Factor Good quad)
open scoped Matrix
noncomputable section

abbrev Factored := Input Entries Raw

theorem factored_time (z : Factored) :
    budget triples family z ≤ z.k*(45*z.n+16*z.a.1+34*z.d.ops.length+68)+23 := by
  apply (envelope triples family z (4*z.n+16*z.a.1+15) (34*z.d.ops.length+20*z.n+30)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)).trans
  exact le_of_eq (by ring)

theorem factored_room (reuse : Bool) (z : Factored) :
    correction triples family reuse z+z.n ≤ 6*z.n+3*z.a.1+3*z.d.ops.length+14 := by
  unfold correction residual image extent pre tail Request.limit Request.base Request.right
  change z.n+1+1+z.n+1+(COO.triplesEnc.encode z.a.2.triples).length+3+
    (SparseFactor.cells z.d.ops z.d.pivot).length+1+extra reuse z.n+z.n+z.n ≤ _
  rw [SparseFactor.cells_length,COO.triples_length]
  unfold COO.height COO.weights COO.columns extra
  split <;> omega

theorem factored_bound :
    UniformComputableInOLogWord (enc triples family) vectorEnc (solve triples family)
      (fun z => (z.k+1)*(z.n+z.a.1+z.d.ops.length+1)) id := by
  apply solve_log triples family true _ (c := 68) (by decide) (by decide)
  · intro z
    apply (factored_room true z).trans
    rw [Nat.succ_mul z.k]
    omega
  · intro z
    apply (factored_time z).trans
    have step : 45*z.n+16*z.a.1+34*z.d.ops.length+68 ≤
        68*(z.n+z.a.1+z.d.ops.length+1) := by omega
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left z.k step) 23).trans
    rw [Nat.succ_mul z.k, Nat.mul_left_comm z.k 68]
    omega

variable {S : Shape} (A : Family S) (z : Input S Raw)
    (M : Matrix (Fin z.n) (Fin z.n) ℝ) (F : Factor z.n)

theorem factor_iterate (act : A.action z.a = M.mulVecLin) (fac : z.d = F.raw)
    (zero : z.x = 0) (rate : z.rate = 1) (i : ℕ) :
    iterate A family z i = SparseFactor.iterate F M z.b i := by
  unfold iterate richardson
  rw [act,fac,zero,rate]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,SparseFactor.iterate,SparseFactor.step,one_smul,
      ← neg_sub (M.mulVecLin _),map_neg,← sub_eq_add_neg]
    rfl

/-- For a zero initial iterate, rate one, and four iterations per bit,
the actual result satisfies the factor's relative energy guarantee. -/
theorem energy_run (reuse : Bool) {p w : ℕ}
    (act : A.action z.a = M.mulVecLin) (fac : z.d = F.raw)
    (zero : z.x = 0) (rate : z.rate = 1) (count : z.k = 4*p)
    (symm : Mᵀ = M) (good : Good F M)
    (hw : width A family reuse z ≤ w) (fit : InputFits w ((enc A family).encode z)) :
    ∃ (v : Vec z.n) (t : ℕ), ExecutesSlice (M := real) w ((program A family reuse).program 0)
        (.initList (.inl 0) ((enc A family).encode z)) (vectorEnc.encode (List.ofFn v)) t ∧
      t ≤ budget A family z ∧ ∀ x, M *ᵥ x = z.b →
        quad M (v-x) ≤ ((1/2 : ℝ)^p)^2 * quad M x := by
  obtain ⟨pc,room⟩ := space A family reuse z hw
  obtain ⟨t,run,bound⟩ := solve_run A family reuse z pc room fit
  refine ⟨iterate A family z z.k,t,run,bound,?_⟩
  rw [factor_iterate A z M F act fac zero rate,count]
  exact fun _ sol => SparseFactor.accuracy F M symm good sol p

end
end MatrixAlgorithms.Preconditioned

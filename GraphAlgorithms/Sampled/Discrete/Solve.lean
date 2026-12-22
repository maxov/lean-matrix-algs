import GraphAlgorithms.Sampled.Discrete.Factor

/-! One random factorization and a deterministic query. Accuracy changes
the refinement budget only. The source size is independent of precision. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
open MatrixAlgorithms.SparseFactor
open Laplacian (problem prepTime)
open Radix (layout)
open Refinement (cache)

variable {n m r k w T Q : ℕ} (G : Graph n m) (b : Vec n) (p : ℕ) {ε : ℝ}

def solve : Block := .seq builder Refinement.query

def solveTime (n m r k p : ℕ) :=
  buildTime n m r k + Refinement.cost n m (drawLimit n m r k) p

def solver (k : ℕ) :=
  job G b p (logCopies n k) k (solve.program 17) (solveTime n m (logCopies n k) k p)

def Accurate (ε : ℝ) (out : Words.Output) :=
  ∃ y : Vec n, out = vectorEnc.encode (List.ofFn y) ∧ G.Relative b y ε

theorem solve_general (src : Words.Source) (hr : 0 < r) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / (1/2))^2 ≤ r)
    (accuracy : ((2:ℝ)^p)⁻¹ ≤ ε)
    (hw : Wide n m r p k w)
    (time : generation src n m r k + solveTime n m r k p ≤ T)
    (queries : requests src n m r k ≤ Q) :
    (job G b p r k (solve.program 17) (solveTime n m r k p)).Guarantee src w T Q (4/(k:ℝ)) (Accurate G b ε) := by
  apply certify G b p (code := solve.program 17) (ok := Accurate G b ε) src hr (by norm_num : (0:ℝ) < 1/2) le_rfl hk copies hw time queries
  intro u h good
  let ω := symbols G b p r k u
  let a := problem G b p
  have valid := le_min (Discrete.run_cap G hr ω) good.2.1
  obtain ⟨d,F,build,rep,_,sys,packed,z,cap⟩ := builder_spec G b p hr hw h valid
  obtain ⟨_,fit,bits⟩ := fits_scale a r (width_limits hw).1
  let F' : Raw a.n a.n := F
  change OutputsSlice d.mem (cache a) (Refinement.packed a F') at packed
  obtain ⟨t,query,out,_⟩ := Refinement.query_spec a F' z sys packed
    ⟨room_of_cap (a := a) (r := r) (F := F') cap fit,bits⟩
  obtain ⟨j,steps,run⟩ := build.seq (query.mono (cost_mono (rep.length.trans good.2.1) n m p))
  have pc : solve.size < 2^12 := by decide
  refine ⟨_,j+1,out.halt run (pc.trans_le (pc_bound hw)),?_,Refinement.answer a F,rfl,?_⟩
  · have hd := good.2.1
    have hs := good.2.2
    unfold solveTime buildTime Radix.allowance
    unfold Radix.allowance at steps
    omega
  intro x hx
  exact (Laplacian.answer_relative G b p (Laplacian.factor_approx G rep good.1) x hx).trans
    (mul_le_mul_of_nonneg_right accuracy (Real.sqrt_nonneg _))

theorem solve_joint (src : Words.Source) (hk : 0 < k) (accuracy : ((2:ℝ)^p)⁻¹ ≤ ε)
    (hw : Wide n m (logCopies n k) p k w)
    (time : generation src n m (logCopies n k) k + solveTime n m (logCopies n k) k p ≤ T)
    (queries : requests src n m (logCopies n k) k ≤ Q) :
    (solver G b p k).Guarantee src w T Q (4/(k:ℝ)) (Accurate G b ε) := by
  exact solve_general G b p src (logCopies_pos n k) hk (half_copies n k) accuracy hw time queries

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

import Algorithms.Laplacian.Variants.Grid.Factor
import Algorithms.Laplacian.Solve.Refinement.Space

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

theorem solved {u : Words.State} (hr : 0 < r) (accuracy : ((2:ℝ)^p)⁻¹ ≤ ε)
    (hw : Wide n m r p k w) (h : Supplied G b p r k u)
    (good : Discrete.Good G r k (1/2) (Discrete.run G hr (symbols G b p r k u))) :
    let start : Cslib.GenericRAM.State real 24 := ⟨0,initial G b p r k u⟩
    let fuel := solveTime n m r k p
    (∃ out j, ExecutesSlice w (solve.program 17) start out j ∧ j ≤ fuel ∧ Accurate G b ε out) ∧
    Clock.Space w (solve.program 17) fuel start (solveTime n m r k 1) := by
  let ω := symbols G b p r k u
  let a := problem G b p
  have valid := le_min (Discrete.run_cap G hr ω) good.2.1
  obtain ⟨d,F,build,rep,_,sys,packed,z,cap⟩ := builder_spec G b p hr hw h valid
  obtain ⟨_,fit,bits⟩ := fits_scale a r (width_limits hw).1
  let F' : Raw a.n a.n := F
  change OutputsSlice d.mem (cache a) (Refinement.packed a F') at packed
  have room : Refinement.room a F' w :=
    ⟨room_of_cap (a := a) (r := r) (F := F') cap fit,bits⟩
  obtain ⟨t,query,out,_⟩ := Refinement.query_spec a F' z sys packed room
  obtain ⟨j,steps,run⟩ := build.seq (query.mono (cost_mono (rep.length.trans good.2.1) n m p))
  have pc : solve.size < 2^12 := by decide
  have code := pc.trans_le (pc_bound hw)
  refine ⟨⟨_,j+1,out.halt run code,?_,Refinement.answer a F,rfl,?_⟩,?_⟩
  · have hd := good.2.1
    have hs := good.2.2
    unfold solveTime buildTime Radix.allowance
    unfold Radix.allowance at steps
    omega
  · intro x hx
    exact (Laplacian.answer_relative G b p (Laplacian.factor_approx G rep good.1) x hx).trans
      (mul_le_mul_of_nonneg_right accuracy (Real.sqrt_nonneg _))


  obtain ⟨j₁,le₁,ex₁⟩ := build
  obtain ⟨j₂,_,ex₂⟩ := query
  have bounds := Clock.Local.seq ex₁ (Refinement.query_peak a F' z sys packed room ex₂)
  have live : real.validMove w (t.regs 17) = true := by
    obtain ⟨ptr,hptr,ok,_⟩ := out
    rw [hptr]
    exact decide_eq_true ok
  have peak := bounds.finish (ex₁.seq ex₂) 17
    (fun i hi => decide_eq_true (hi.trans_lt code)) live (solveTime n m r k p)
  intro i hi y hist
  obtain ⟨W,le,fr⟩ := peak i hi y hist
  refine ⟨W,le.trans ?_,fr⟩
  change j₁+(23+(4*n+12+(3*n+(Refinement.stepCost n m F.ops.length+2)+1))) ≤ _
  have dl := rep.length.trans good.2.1
  have hd := good.2.1
  have hs := good.2.2
  unfold solveTime buildTime Refinement.cost Refinement.stepCost
  omega

theorem solve_general (src : Words.Source) (hr : 0 < r) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / (1/2))^2 ≤ r)
    (accuracy : ((2:ℝ)^p)⁻¹ ≤ ε)
    (hw : Wide n m r p k w)
    (time : generation src n m r k + solveTime n m r k p ≤ T)
    (queries : requests src n m r k ≤ Q) :
    (job G b p r k (solve.program 17) (solveTime n m r k p)).Guarantee src w T Q (4/(k:ℝ)) (Accurate G b ε) := by
  apply certify G b p (code := solve.program 17) (ok := Accurate G b ε) src hr (by norm_num : (0:ℝ) < 1/2) le_rfl hk copies hw time queries
  exact fun _ h good => (solved G b p hr accuracy hw h good).1

theorem solve_joint (src : Words.Source) (hk : 0 < k) (accuracy : ((2:ℝ)^p)⁻¹ ≤ ε)
    (hw : Wide n m (logCopies n k) p k w)
    (time : generation src n m (logCopies n k) k + solveTime n m (logCopies n k) k p ≤ T)
    (queries : requests src n m (logCopies n k) k ≤ Q) :
    (solver G b p k).Guarantee src w T Q (4/(k:ℝ)) (Accurate G b ε) := by
  exact solve_general G b p src (logCopies_pos n k) hk (half_copies n k) accuracy hw time queries

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

import Algorithms.Laplacian.Variants.Grid.Build
import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Valid
import Algorithms.Machine.Randomness.Sampling.Words.Client

/-! End-to-end randomized factor construction from integer words or bits.
The clock charges every run. Timeout and buffer exhaustion are included
in the same exceptional set as the spectral approximation failures. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
open MatrixAlgorithms.SparseFactor
open Laplacian (problem prepTime)
open Radix (layout)
open Refinement (cache)

open Laplacian (Encodes Sandwich ldlt)
open Discrete (count bits limit)
variable {n m r k w T Q : ℕ} (G : Graph n m) (b : Vec n) (p : ℕ) {ε : ℝ}

def job (r k : ℕ) (program : Program real 24) (fuel : ℕ) : Words.Client 24 :=
  ⟨front G b p r (Discrete.alphabet n m r k) (limit n m r k),program,fuel,
    base G b p r,count n m r k,bits n m r k⟩

def generation (src : Words.Source) (n m r k : ℕ) :=
  Words.time src (count n m r k) (bits n m r k)

def requests (src : Words.Source) (n m r k : ℕ) :=
  Words.queries src (count n m r k) (bits n m r k)

theorem certify (src : Words.Source) {code : Program real 24} {fuel : ℕ}
    {ok : Words.Output → Prop} (hr : 0 < r) (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (hw : Wide n m r p k w)
    (time : generation src n m r k + fuel ≤ T) (queries : requests src n m r k ≤ Q)
    (exec : ∀ t, Supplied G b p r k t →
      Discrete.Good G r k ε (Discrete.run G hr (symbols G b p r k t)) →
      ∃ out j, ExecutesSlice (M := real) w code ⟨0,initial G b p r k t⟩ out j ∧
        j ≤ fuel ∧ ok out) :
    (job G b p r k code fuel).Guarantee src w T Q (4/(k:ℝ)) ok := by
  let event (x : Discrete.Words n m r k (Discrete.alphabet n m r k)) :=
    Discrete.Good G r k ε (Discrete.run G hr (Random.stream x))
  exact Words.Client.verify _ src (buffer_fits G b p hw) (width_limits hw).2.2.1 time queries
    event (Discrete.trial G hr he half hk copies (Discrete.enough ..) event (fun _ h => h)) exec

def buildTime (n m r k : ℕ) :=
  Radix.allowance n m r + extra n (limit n m r k) + 295*drawLimit n m r k

def factor (r k : ℕ) :=
  job G 0 0 r k (builder.program 7) (buildTime n m r k)

def AccurateFactor (ε : ℝ) (d : ℕ) (out : Words.Output) :=
  ∃ F : Raw n n, ∃ L, out = resultEnc.encode ⟨n,F⟩ ∧ Encodes F L ∧ Sandwich G ε (ldlt F L) ∧
    F.ops.length ≤ d ∧ Schur.nnz L ≤ n+d

theorem pc_bound {p : ℕ} (hw : Wide n m r p k w) : 2^12 ≤ 2^w :=
  Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw)

theorem factor_joint (src : Words.Source) (hr : 0 < r) (he : 0 < ε)
    (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r) (hw : Wide n m r 0 k w)
    (time : generation src n m r k + buildTime n m r k ≤ T) (queries : requests src n m r k ≤ Q) :
    (factor G r k).Guarantee src w T Q (4/(k:ℝ)) (AccurateFactor G ε (drawLimit n m r k)) := by
  apply certify G 0 0 src hr he half hk copies hw time queries
  intro u h good
  let ω := symbols G 0 0 r k u
  have valid := le_min (Discrete.run_cap G hr ω) good.2.1
  obtain ⟨t,F,⟨j,le,exec⟩,rep,out,_⟩ := builder_spec G 0 0 hr hw h valid
  obtain ⟨L,enc,nnz⟩ := Laplacian.encoded G hr
    (Discrete.valid ω (Fin.succ_injective n) _) rep
  have pc : builder.size < 2^12 := by decide
  refine ⟨_,j+1,out.halt exec (pc.trans_le (pc_bound hw)),?_,F,L,rfl,enc,
    Laplacian.matrix_bound G enc (Laplacian.factor_approx G rep good.1),
    rep.length.trans good.2.1,nnz.trans (Nat.add_le_add_left good.2.1 _)⟩
  have hd := good.2.1
  have hs := good.2.2
  unfold buildTime Radix.allowance at *
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

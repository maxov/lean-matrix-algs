import GraphAlgorithms.Sampled.Discrete.Cost

/-! Public randomized solver bounds. Both the time and query budgets
hold on every branch, including exhausted executions. The 4/k error
covers the whole event of failing to return a suitable encoded output. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m k a c w : ℕ} (G : Graph n m) (b : Vec n) {ε : ℝ}

/-- In the word model the entropy multiplier is one. In the bit model
it is logarithmic when m ≤ n^c. -/
theorem cholesky (src : Words.Source) (hk : 0 < k) (poly : k ≤ n^a)
    (size : Size src n m c) (edges : 0 < m) (vertices : n ≤ 2*m)
    (hw : Wide n m (logCopies n k) 0 k w) :
    let q := rate src n a c * cubic n m a
    (factor G (logCopies n k) k).Guarantee src w (40*q) q (4/(k:ℝ))
      (AccurateFactor G (1/2) (drawLimit n m (logCopies n k) k)) := by
  obtain ⟨calls,time,_⟩ := costs src poly size edges vertices 0
  exact factor_joint G src (logCopies_pos n k) (by norm_num) le_rfl hk
    (half_copies n k) hw time calls

/-- The relative energy bound is simultaneous against every exact solution.
The precision budget is charged once per refinement step. -/
theorem relative (src : Words.Source) (he : 0 < ε) (hk : 0 < k) (poly : k ≤ n^a)
    (size : Size src n m c) (edges : 0 < m) (vertices : n ≤ 2*m)
    (hw : Wide n m (logCopies n k) (precision ε) k w) :
    let u := cubic n m a
    let q := rate src n a c * u
    (solver G b (precision ε) k).Guarantee src w (40*q+u*precision ε) q (4/(k:ℝ)) (Accurate G b ε) := by
  obtain ⟨calls,_,time⟩ := costs src poly size edges vertices (precision ε)
  exact solve_joint G b _ src hk (precision_le he) hw time calls

theorem solve_words (he : 0 < ε) (hk : 0 < k) (poly : k ≤ n^a)
    (edges : 0 < m) (vertices : n ≤ 2*m)
    (hw : Wide n m (logCopies n k) (precision ε) k w) :
    let u := cubic n m a
    (solver G b (precision ε) k).Guarantee .word w (40*u+u*precision ε) u (4/(k:ℝ))
      (Accurate G b ε) := by
  simpa only [rate,one_mul] using relative G b .word he hk poly
    (c := 0) (by intro h; cases h) edges vertices hw

theorem solve_bits (he : 0 < ε) (hk : 0 < k) (poly : k ≤ n^a) (size : m ≤ n^c)
    (edges : 0 < m) (vertices : n ≤ 2*m)
    (hw : Wide n m (logCopies n k) (precision ε) k w) :
    let u := cubic n m a
    let q := Discrete.bitFactor a c * (1+Nat.clog 2 n) * u
    (solver G b (precision ε) k).Guarantee .bit w (40*q+u*precision ε) q (4/(k:ℝ))
      (Accurate G b ε) :=
  relative G b .bit he hk poly (fun _ => size) edges vertices hw

open Matrix in
theorem connected (src : Words.Source) (conn : G.PositiveConnected) (hn : 1 < n)
    (sum : ∑ i, b i = 0) (he : 0 < ε) (hk : 0 < k) (poly : k ≤ n^a)
    (size : Size src n m c) (hw : Wide n m (logCopies n k) (precision ε) k w) :
    let u := cubic n m a
    let q := rate src n a c * u
    ∃ x : Vec n, G.lap *ᵥ x = b ∧ (∑ i, x i) = 0 ∧
      (solver G b (precision ε) k).Guarantee src w (40*q+u*precision ε) q (4/(k:ℝ))
        (fun out => ∃ y : Vec n, out = vectorEnc.encode (List.ofFn y) ∧
          G.seminorm (y - x) ≤ ε * G.seminorm x) := by
  obtain ⟨x,⟨sol,zero⟩,_⟩ := conn.centered (by omega) sum
  have vertices := Radix.vertices_le G (conn.covers hn)
  have h := relative G b src he hk poly size (by omega) vertices hw
  refine ⟨x,sol,zero,h.queries,h.allowed,h.meanQueries,h.meanTime,h.time,h.space,?_⟩
  refine le_trans (Cslib.ProbComp.expectReal_mono_on_support ?_) h.failure
  intro cfg _
  unfold Words.miss
  split_ifs with done ok ok
  · exact le_rfl
  · exact zero_le_one
  · obtain ⟨t,out,j,halt,exec,le,y,eq,good⟩ := ok
    exact (done ⟨t,out,j,halt,exec,le,y,eq,good x sol⟩).elim
  exact le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

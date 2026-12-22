import AlgorithmTests.Graph.Laplacian
import GraphAlgorithms.Sampled.Discrete.Public

/-! The same singular chain with parallel edges now receives randomness
from actual Frontier queries. Relative energy error is measured against
its explicit centered solution. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream.Checks
open RAMLib MatrixAlgorithms Laplacian.Checks
noncomputable section

theorem chain_run (src : Words.Source) {w : ℕ}
    (hw : Wide 3 3 (logCopies 3 16) (precision (1/10)) 16 w) :
    let u := cubic 3 3 3
    let q := rate src 3 3 1 * u
    (solver chain ![1,0,-1] (precision (1/10)) 16).Guarantee src w
      (40*q+u*precision (1/10)) q (1/4)
      (fun out => ∃ y : Vec 3, out = vectorEnc.encode (List.ofFn y) ∧
        chain.seminorm (y - ![1,0,-1]) ≤ (1/10) * chain.seminorm ![1,0,-1]) := by
  have sum : ∑ i : Fin 3, (![1,0,-1] : Vec 3) i = 0 := by norm_num [Fin.sum_univ_three]
  obtain ⟨x,sol,zero,h⟩ := Stream.connected chain ![1,0,-1] src Laplacian.Checks.connected
    (by decide) sum (by norm_num : (0:ℝ) < 1/10) (by decide : 0 < 16)
    (by decide : 16 ≤ 3^3) (c := 1) (fun _ => by decide) hw
  have eq : x = ![1,0,-1] := (Laplacian.Checks.connected.centered (by decide) sum).unique
    ⟨sol,zero⟩ ⟨centered,sum⟩
  subst x
  rw [show 4/((16:ℕ):ℝ) = 1/4 by norm_num] at h
  exact h

theorem bit_count (n m r k : ℕ) :
    requests .bit n m r k = Discrete.bits n m r k * requests .word n m r k := by
  simp [requests,Words.queries,Words.calls]

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream.Checks

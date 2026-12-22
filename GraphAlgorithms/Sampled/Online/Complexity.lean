import GraphAlgorithms.Sampled.Online.Iteration

/-! Total solver costs at inverse-square failure, including the finite
deadline. The two sources have different additive overheads. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open GraphAlgorithms.Schur Matrix
variable {q : ℕ} {A : Mat n}

private theorem log_product (a b : ℕ) :
    Nat.clog 2 (a*b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem sparse_bits (hn : 1 < n) (e : Fin q ≃ ↥(Sparse.upper A)) :
    Setup.bits n q 2 (1/2) ≤ 80*(1+Nat.clog 2 n) := by
  let L := levels n (confidence n 2)
  have count : q ≤ n*n := by
    have le : nnz A ≤ n*n := card_bound A
    exact (Sparse.records e).trans le
  have c : Setup.copies n 2 (1/2) = 1024*(L*L) := by
    have eq : ⌈((1/2:ℝ)⁻¹)⌉₊ = 2 := by norm_num
    rw [Setup.copies,copiesFor,eq]
    unfold L
    ring
  have cap : (q+n)*Setup.copies n 2 (1/2) + 1 ≤ 4096*((n*n)*(L*L)) := by
    rw [c]
    have nn : n ≤ n*n := Nat.le_mul_of_pos_right n (by omega)
    have hl : 0 < L := levels_pos _ _
    have lt : 0 < (n*n)*(L*L) := by positivity
    have upper := Nat.mul_le_mul_right (1024*(L*L)) (by omega : q+n ≤ 2*(n*n))
    linarith
  have log := (Nat.clog_monotone 2 cap).trans (log_product 4096 ((n*n)*(L*L)))
  have a := log_product (n*n) (L*L)
  have b := log_product n n
  have z := log_product L L
  have hl : Nat.clog 2 L ≤ L := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have l : L = 1+Nat.clog 2 n + exponent n 2 := levels_eq n 2
  have k : exponent n 2 = 3 + 2*Nat.clog 2 n := by norm_num [exponent]
  have num : Nat.clog 2 4096 = 12 := by decide
  unfold Setup.bits digits
  omega
where
  card_bound (A : Mat n) : nnz A ≤ n*n := by
    simpa [nnz] using (Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n))
      (fun p => A p.1 p.2 ≠ 0))

def costScale (kind : Words.Source) (n : ℕ) (ε : ℝ) : ℕ :=
  match kind with
  | .word => 10+precision ε
  | .bit => 13+480*(1+Nat.clog 2 n)+precision ε

def queryScale (kind : Words.Source) (n : ℕ) : ℕ :=
  match kind with
  | .word => 1
  | .bit => 80*(1+Nat.clog 2 n)

/-- In particular the bit source pays for the log-sized digits only
during construction. The same stored factor serves all iterations. -/
theorem solver_cost (G : Graph n m) (b : Vec n) (conn : G.PositiveConnected) (hn : 1 < n)
    (sum : ∑ i, b i = 0) (ep : 0 < ε) (e : Fin q ≃ ↥(Sparse.upper G.lap))
    (kind : Words.Source) :
    let H := Sparse.graph G.lap e
    let B := Graph.pinv conn (by omega)
    let j := solveJob H b kind 2 ε (B *ᵥ b)
    ResultBound H 2 (1/2) j ∧
    (j.peak q 2 (1/2):ℝ) ≤ 76800000000*costScale kind n ε*cubicWork G.lap ∧
    (j.calls q 2 (1/2):ℝ) ≤ 8000000*queryScale kind n*cubicWork G.lap := by
  obtain ⟨_,bound,peak⟩ := sparse12 G b conn hn sum ep e kind
  have le : loadFactor (device kind n q 2 (1/2) ε) (precision ε) ≤ costScale kind n ε ∧
      (device kind n q 2 (1/2) ε).calls ≤ queryScale kind n := by
    cases kind with
    | word => exact ⟨le_rfl,le_rfl⟩
    | bit =>
      obtain ⟨time,calls⟩ := bit_cost n q (precision ε) 2 (1/2) ε
      rw [time,calls,costScale,queryScale]
      have := sparse_bits hn e
      omega
  have pos : 0 ≤ cubicWork G.lap := by unfold cubicWork; positivity
  refine ⟨bound,peak.trans ?_,bound.rates.random.trans ?_⟩
  · gcongr
    exact le.1
  refine (mul_le_mul_of_nonneg_left (fixed_le e) (by positivity)).trans ?_
  rw [show ∀ c : ℝ, 500000*c*(16*cubicWork G.lap) = 8000000*c*cubicWork G.lap from fun c => by ring]
  gcongr
  exact le.2

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

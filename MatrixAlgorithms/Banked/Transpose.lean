import MatrixAlgorithms.Banked.Sparse

namespace RealRAM
noncomputable section

/-- A physical prefix copy for address-valued data. -/
def copyWords (count : NatExpr 0 true) (a b : BankId) :=
  Code.forRange count (.storeNat b idx (.load a idx))

structure WordsCopied (b : BankId) (s t : Memory) (n : ℕ) (x : Fin n → ℕ) : Prop where
  scalar : t.scalar = s.scalar
  nat : ∀ a, a ≠ b → t.nat a = s.nat a
  copied : ∀ i : Fin n, t.nat b i = x i

theorem copyWords_spec {n : ℕ} (s : Memory) (count : NatExpr 0 true) (a b : BankId) (x : Fin n → ℕ)
    (size : count.read emptyEnv s = n) (ne : a ≠ b) (read : ∀ i : Fin n, s.nat a i = x i) :
    Hoare (copyWords count a b) (· = s) (fun t => WordsCopied b s t n x) (count.cost + 1 + n * 6) := by
  let I : ℕ → Assertion := fun k t => t.scalar = s.scalar ∧ (∀ d, d ≠ b → t.nat d = s.nat d) ∧
    ∀ i : Fin n, i.val < k → t.nat b i = x i
  have loop : Hoare (copyWords count a b) (· = s) (I n) (count.cost + 1 + n * 6) := by
    apply Hoare.loop_const count n I 4
    · rintro t ht
      subst t
      exact ⟨size, rfl, fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    intro k hk t ht
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.writeNat b k (t.nat a k))
    refine ⟨ht.1, fun d hd => ?_, ?_⟩
    · simp [Memory.writeNat, hd, ht.2.1 d hd]
    intro i hi
    by_cases h : i.val = k
    · subst k
      simp [Memory.writeNat, ht.2.1 a ne, read i]
    · simp [Memory.writeNat, h, ht.2.2 i (by omega)]
  exact loop.post fun _ h => ⟨h.1, h.2.1, fun i => h.2.2 i i.isLt⟩

namespace COO
variable {m n z : ℕ} (A : COO m n z)

/-- Copy all three arrays to disjoint destination banks. The last three
assignments swap the dimension headers in place, using natural bank 5. -/
def transposeCopy :=
  copyWords (header 2) 2 3 ;;
  copyWords (header 2) 1 4 ;;
  tabulate (header 2) 2 (.load 1 idx) ;;
  .storeNat 5 (.lit 0) (header 0) ;;
  .storeNat 0 (.lit 0) (header 1) ;;
  .storeNat 0 (.lit 1) (.load 5 (.lit 0))

theorem transpose_copy :
    Hoare transposeCopy (A.Stored 0 1 1 2 1) (A.swap.Stored 0 1 3 4 2)
      ((3 + z*6) + ((3 + z*6) + ((3 + z*6) + (4 + (4 + 4))))) := by
  apply liftHoare
  intro s h
  apply (copyWords_spec s (header 2) 2 3 (fun i => (A.col i).val) h.entries
    (by decide) h.col).bind
  intro t ht
  have sz : t.nat 0 2 = z := by rw [ht.nat 0 (by decide), h.entries]
  apply (copyWords_spec t (header 2) 1 4 (fun i => (A.row i).val) sz (by decide)
    (fun i => by rw [ht.nat 1 (by decide), h.row i])).bind
  intro u hu
  have nh : u.nat 0 = s.nat 0 := (hu.nat 0 (by decide)).trans (ht.nat 0 (by decide))
  have val : Holds 1 A.value u := fun i => by rw [hu.scalar, ht.scalar, h.value i]
  apply (tabulate_spec emptyEnv u (header 2) 2 (.load 1 idx) A.value
    (show u.nat 0 2 = z by rw [nh, h.entries]) (fun i _ f _ => f.keep (by decide) val i)).bind
  rintro v ⟨f, hv⟩ w hw
  subst w
  refine ⟨?_, le_rfl⟩
  change A.swap.Stored 0 1 3 4 2 (((v.writeNat 5 0 (v.nat 0 0)).writeNat 0 0 (v.nat 0 1)).writeNat
    0 1 (v.nat 0 0))
  have r : v.nat 3 = t.nat 3 := by rw [f.nat, hu.nat 3 (by decide)]
  have c : v.nat 4 = u.nat 4 := by rw [f.nat]
  have dim : v.nat 0 = s.nat 0 := by rw [f.nat, nh]
  exact ⟨by simp [Memory.writeNat, dim, h.width], by simp [Memory.writeNat, dim, h.height],
    by simp [Memory.writeNat, dim, h.entries],
    fun i => by simp [Memory.writeNat, r, ht.copied i, swap],
    fun i => by simp [Memory.writeNat, c, hu.copied i, swap], hv⟩

end COO
end
end RealRAM

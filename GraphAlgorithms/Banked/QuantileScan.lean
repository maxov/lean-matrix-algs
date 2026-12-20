import GraphAlgorithms.Banked.Quantile

namespace RealRAM
noncomputable section

/-- A measured loop rule for a known initial state. The same prefix
invariant proves correctness, time and peak on the same execution. -/
theorem Triple.measuredLoop {d : ℕ} {ext : Bool} (body : Code ext (d+1)) (e : Env d)
    (s : Memory) (bound : NatExpr d ext) (k c m : ℕ) (I : ℕ → Assertion)
    (init : bound.read e s = k ∧ bound.peak e s ≤ m ∧ I 0 s)
    (step : ∀ i, i < k → ∀ t, I i t →
      let r := run body (push i e) t
      I (i+1) r.value ∧ r.usage.steps ≤ c ∧ r.usage.peakNat ≤ m) :
    let r := run (.forRange bound body) e s
    I k r.value ∧ r.usage.steps ≤ bound.cost + 1 + k * (c+2) ∧ r.usage.peakNat ≤ m := by
  have time : Hoare (.forRange bound body) (· = s) (I k) (bound.cost + 1 + k * (c+2)) e :=
    Hoare.loop_const bound k I c (by rintro _ rfl; exact ⟨init.1,init.2.2⟩)
      (fun i hi t ht => ⟨(step i hi t ht).1,(step i hi t ht).2.1⟩)
  apply Triple.withPeak time m _ s rfl
  apply Triple.loop_peak bound k m (fun i _ => I i)
  · rintro _ rfl; exact init
  · exact fun i hi _ _ t ht => ⟨(step i hi t ht).1,(step i hi t ht).2.2⟩

end
end RealRAM

namespace GraphAlgorithms.Quantile
open RealRAM
noncomputable section
variable {d : ℕ}

def count : NatExpr d true := .load 8 (.lit 0)
def bits : NatExpr d true := .load 8 (.lit 1)
def height (n : ℕ) := Nat.clog 2 n
def peak (n : ℕ) := max 17 (max (2*n+1) (height n))

def item (b : Bool) : ScalarExpr 1 true := if b then .one else .load 9 idx
def scanBody (b : Bool) : Extended 1 :=
  .store 12 (.add idx (.lit 1)) (.add (.load 12 idx) (item b))
def scan (b : Bool) : Extended 0 :=
  .store 12 (.lit 0) .zero ;; .forRange count (scanBody b)

structure Table (a : Input) (b : Bool) (s : Memory) : Prop where
  size : s.nat 8 0 = a.n
  depth : s.nat 8 1 = height a.n
  tickets : Holds (if b then 11 else 10) (a.tape b) s
  cumulative : ∀ j, j ≤ a.n → s.scalar 12 j = cum (a.weight b) j

theorem scan_spec (a : Input) (b : Bool) (s : Memory) (hs : inputs.holds a s) :
    let r := run (scan b) emptyEnv s
    Table a b r.value ∧ r.usage.steps ≤ 6 + a.n*11 ∧ r.usage.peakNat ≤ peak a.n := by
  let I (i : ℕ) (t : Memory) := ScalarFrame 12 s t ∧
    ∀ j, j ≤ i → t.scalar 12 j = cum (a.weight b) j
  let z := s.write 12 0 0
  have init : count.read emptyEnv z = a.n ∧ count.peak emptyEnv z ≤ peak a.n ∧ I 0 z := by
    refine ⟨hs.1,?_,(ScalarFrame.refl _ _).write _ _,?_⟩
    · change max 0 (max 8 (s.nat 8 0)) ≤ _
      rw [hs.1]; unfold peak; omega
    · intro j le
      have := Nat.eq_zero_of_le_zero le
      simp [this,z,first]
  have step (i : ℕ) (hi : i < a.n) (t : Memory) (ht : I i t) :
      let r := run (scanBody b) (push i emptyEnv) t
      I (i+1) r.value ∧ r.usage.steps ≤ 9 ∧ r.usage.peakNat ≤ peak a.n := by
    let j : Fin a.n := ⟨i,hi⟩
    have v : (item b).read (push i emptyEnv) t = a.weight b j := by
      cases b
      · exact (ht.1.keep (by decide) hs.2.2.1) j
      rfl
    have val : (run (scanBody b) (push i emptyEnv) t).value =
        t.write 12 (i+1) (cum (a.weight b) (i+1)) := by
      change t.write 12 (i+1) (t.scalar 12 i + (item b).read (push i emptyEnv) t) = _
      rw [v,ht.2 _ le_rfl,← succ _ j]
    refine ⟨?_,?_,?_⟩
    · rw [val]
      refine ⟨ht.1.write _ _,fun l hl => ?_⟩
      rw [read_write]
      split
      · subst l; rfl
      exact ht.2 _ (by omega)
    · cases b
      · exact le_rfl
      · change 8 ≤ 9; decide
    · cases b <;> simp [scanBody,item,idx,Code.run,ScalarExpr.eval,NatExpr.eval,Usage.append,
        ScalarExpr.peak,NatExpr.peak,NatExpr.read,peak,push] <;> omega
  obtain ⟨⟨fr,h⟩,tm,pk⟩ := Triple.measuredLoop (scanBody b) emptyEnv z count a.n 9
    (peak a.n) I init step
  let t := run (Code.forRange count (scanBody b)) emptyEnv z
  change Table a b t.value ∧ 3 + t.usage.steps ≤ _ ∧ max 12 t.usage.peakNat ≤ _
  refine ⟨⟨by rw [fr.nat]; exact hs.1,by rw [fr.nat]; exact hs.2.1,?_,h⟩,
    by rw [show 6 + a.n*11 = 3+(3+a.n*11) by omega]; exact Nat.add_le_add_left tm 3,max_le (by unfold peak; omega) pk⟩
  cases b
  · exact fr.keep (by decide) hs.2.2.2.1
  exact fr.keep (by decide) hs.2.2.2.2

end
end GraphAlgorithms.Quantile

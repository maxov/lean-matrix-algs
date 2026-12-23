import Algorithms.Solvers.Chebyshev.Step
import Algorithms.Solvers.VectorLoop

/-! The count-driven and tolerance-driven loops share their vector
footprint and the charging argument. Only the stopping test, register
convention and fixed costs of each pass differ. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G)
  {w : ℕ}

/-- Keep the query prices on the actual trajectory. Charge the guard
and jump separately from the body, and the final test and halt once. -/
def charge (passes setup overhead : ℕ) :=
  setup + ((∑ i ∈ Finset.range passes, (cost A B z i + 32*z.n+overhead+2))+2)+1

theorem charge_le {passes setup overhead T : ℕ}
    (bound : ∀ i < passes, cost A B z i ≤ T) :
    charge A B z passes setup overhead ≤ setup+3+passes*(T+32*z.n+overhead+2) := by
  exact VectorLoop.total_le (fun i => cost A B z i + 32*z.n + overhead) passes setup
    (T := T+32*z.n+overhead) (fun i hi =>
      Nat.add_le_add_right (Nat.add_le_add_right (bound i hi) _) _)

/-- A partial pass is charged at its full time bound. At every loop
boundary only the output and three temporary vectors can change. -/
def storage (n setup overhead T : ℕ) := setup + (4*n + (T+32*n+overhead+2))

theorem run_checked {r k setup overhead : ℕ} [NeZero r] (input : Cells)
    (init body : Code real r) (test : Cond real r) (I : ℕ → ℕ → Data real r → Prop)
    (pc : (.seq init (.loop test body) : Code real r).size < 2^w)
    (start : ∃ s, Exec w init
      (State.initList (M := real) (.inl 0) input).data s setup ∧ I 0 w s)
    (guard : ∀ i u y, i ≤ k → I i u y → test.eval u y = some (decide (i < k)))
    (step : ∀ i u y, i < k → I i u y → ∃ t,
      ExecWithin u body y t (cost A B z i + 32*z.n + overhead) ∧
      I (i+1) u t ∧ Frame Set.univ (writable A B z) y t)
    (finish : ∀ t, I k w t → t.regs 0 = .inl 0 ∧
      slice 0 vectorEnc w (List.ofFn (iterate A B z k)) t) :
    (∃ j, ExecutesSlice w (Code.program (M := real) (.seq init (.loop test body)) 0)
        (.initList (.inl 0) input) (vectorEnc.encode (List.ofFn (iterate A B z k))) j ∧
        j ≤ charge A B z k setup overhead) ∧
    ∀ T, (∀ i < k, cost A B z i ≤ T) → ∀ fuel,
      Clock.Space w (Code.program (M := real) (.seq init (.loop test body)) 0) fuel
        (.initList (.inl 0) input) (storage z.n setup overhead T) := by
  obtain ⟨s,ex,h⟩ := start
  obtain ⟨run,peak⟩ := VectorLoop.run (fun i => cost A B z i + 32*z.n+overhead) k setup
    input (iterate A B z k) (extent A.toStorage B.toStorage z)
    (limit A.toStorage B.toStorage z) le_rfl init body test I pc
    ⟨s,ex.within,h⟩ guard step finish
  exact ⟨run,fun T bound => peak (T+32*z.n+overhead) fun i hi =>
    Nat.add_le_add_right (Nat.add_le_add_right (bound i hi) _) _⟩

end MatrixAlgorithms.Chebyshev.RAM

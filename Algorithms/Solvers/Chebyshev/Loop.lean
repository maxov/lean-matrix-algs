import Algorithms.Solvers.Chebyshev.Step
import Computation.Memory.Peak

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
  have total : (∑ i ∈ Finset.range passes, (cost A B z i + 32*z.n+overhead+2)) ≤
      passes*(T+32*z.n+overhead+2) := by
    conv_rhs => rw [← Finset.card_range passes,← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i hi
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (bound i (Finset.mem_range.mp hi)) _) _) _
  unfold charge
  omega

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
  obtain ⟨t,⟨n,le,run⟩,last,_⟩ :=
    Realizes.foldRange (c := test) (body := body) (m := k)
      (fun i u (_ : Unit) => I i u) (fun _ _ => ())
      (fun i _ => cost A B z i + 32*z.n+overhead)
      (fun i u _ y => guard i u y)
      (fun i lt u _ y => step i u y lt)
      (F := Frame Set.univ (writable A B z)) Frame.refl
      (fun _ _ _ f g => f.trans g) w () s h
  obtain ⟨zero,out⟩ := finish t last
  have full := ex.seq run
  refine ⟨⟨_,out.halt full pc,Nat.add_le_add_right (Nat.add_le_add_left le setup) _⟩,?_⟩
  intro T bound
  let W := Finset.Ico 1 (1+z.n) ∪ Finset.Ico (extent A B z) (limit A B z)
  have size : W.card ≤ 4*z.n := by
    apply (Finset.card_union_le ..).trans
    simp [limit]; omega
  have done (y) (hy : I k w y) : test.eval w y = some false :=
    (guard k w y le_rfl hy).trans (by simp)
  have next (i : ℕ) (hi : i < k) (y) (hy : I i w y) :
      test.eval w y = some true ∧
        ∃ a m, m ≤ T+32*z.n+overhead ∧ Exec w body y a m ∧
          I (i+1) w a ∧ Frame Set.univ (↑W) y a := by
    obtain ⟨a,⟨m,le,exec⟩,post,fr⟩ := step i w y hi hy
    have := bound i hi
    exact ⟨(guard i w y hi.le hy).trans (by simp [hi]),
      a,m,by omega,exec,post,by simpa [W,writable] using fr⟩
  obtain ⟨_,_,proof,_,safe⟩ := Clock.loop W (fun i => I i w) h done next
  rw [(proof.unique run).2] at safe
  have small : Clock.Local w (.loop test body) s n (4*z.n+(T+32*z.n+overhead+2)) := by
    intro pre post i hi y runs
    obtain ⟨U,card,f⟩ := safe pre post i hi y runs
    exact ⟨U,by omega,f⟩
  exact (Clock.Local.seq ex small).finish full 0 (fun j hj => decide_eq_true (hj.trans_lt pc))
    (by rw [zero]; exact decide_eq_true (Nat.two_pow_pos w))

end MatrixAlgorithms.Chebyshev.RAM

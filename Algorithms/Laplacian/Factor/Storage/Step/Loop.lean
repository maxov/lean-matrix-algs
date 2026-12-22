import Algorithms.Laplacian.Factor.Storage.Step.Round

/-! Pay for a historical row once, on deleting its vertex. Each new edge
creates at most two future visits, regardless of how long its endpoints live. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {supply : Supply (n+1) M}
  {v : Fin q → Fin (n+1)}

def credit {N : ℕ} (a : Store N) := a.batchBudget + 88*a.draws
def loopTime {N : ℕ} (q : ℕ) (z : Store N) := q*(Pool.Machine.fee q+60)+2+credit z

theorem pay_step (hk : k ∈ V) (t : Tape (degree a.edges k))
    {b : ℕ} {z : Store (n+1)}
    (rest : b+credit (a.step k t) ≤
      19*potential (H ++ batch a.edges k t) (V.erase k) + loopTime q z) :
    price (q+1) (degree H k) (degree a.edges k) + b + 2 + credit a ≤
      19*potential H V + loopTime (q+1) z := by
  have p := pay H k hk (batch a.edges k t)
  rw [show (batch a.edges k t).length = degree a.edges k from List.length_ofFn] at p
  have mono : Pool.Machine.fee q ≤ Pool.Machine.fee (q+1) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.clog_monotone _ (Nat.le_succ q))) _
  have := Nat.mul_le_mul_left q (Nat.add_le_add_right mono 60)
  simp only [price,loopTime,credit,Store.step,Nat.succ_mul] at rest ⊢
  omega

def loop : Block := .loop (belowLength 0 2) round

theorem loop_spec (h : State x supply V v a dead H s) (hq : q ≤ n+1)
    (le : a.edges.length ≤ M) (fit : x.high < 2^w) :
    let z := follow supply v hq a le
    ∃ t b, ExecWithin w loop s t b ∧ Header x t ∧ Packed ∅ z x.factor ((n+1)*M) t ∧
      z.draws ≤ (n+1)*M ∧ (∀ j, j < x.pool → t.mem j = s.mem j) ∧
      b+credit a ≤ 19*potential H V + loopTime q z := by
  induction q generalizing a dead V H s with
  | zero =>
    have empty : V = ∅ := by ext k; simp [h.pool.mem]
    rw [empty] at h ⊢
    have test := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) h.header.zero h.pool.size
    refine ⟨s,2,⟨2,le_rfl,.loop_exit (test.trans (by simp))⟩,
      h.header,?_,?_,fun _ _ => rfl,?_⟩
    · rw [follow]; exact h.packed
    · simpa [follow] using h.draws
    simp [follow,loopTime]
  | succ q ih =>
    have eq := x.layout
    have test := wordLt_eval (Nat.two_pow_pos w) (by omega : q+1 < 2^w)
      h.header.zero h.pool.size
    let i := slot supply hq
    let k := v i
    let z := pairs supply k le
    obtain ⟨u,run,next,mu⟩ := round_spec h hq le fit
    obtain ⟨t,b,tail,ht,out,draws,mt,cost⟩ :=
      ih next (Nat.le_of_succ_le hq) (step_size le k z)
    have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
    simp only [follow]
    exact ⟨t,_,.loop_iter (test.trans (by simp)) run tail,ht,out,draws,
      fun j hj => (mt _ hj).trans (mu _ hj),pay_step hk z cost⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

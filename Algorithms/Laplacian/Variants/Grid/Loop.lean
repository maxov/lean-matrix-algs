import Algorithms.Laplacian.Factor.Storage.Step.Scatter
import Algorithms.Laplacian.Variants.Grid.Batch

namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {R limit : ℕ} {ω : ℕ → Fin R}
  {v : Fin q → Fin (n+1)}

def round : Block := .seq choose (.seq projectRow (.seq sample commit))

def price (q h d e : ℕ) := Pool.Machine.fee q + 102 + 19*h + 215*d + 7*e

theorem round_spec {v : Fin (q+1) → Fin (n+1)} (h : StateWith x (Source x ω limit a.draws) V v a dead H s)
    (square : M*M < 2^w)
    (hq : q+1 ≤ n) (le : a.edges.length ≤ M) (fit : x.high < 2^w) :
    let i := Discrete.pivot q (ω q)
    let k := v i
    let z := Discrete.row ω a k
    a.draws + degree a.edges k ≤ limit →
    ∃ t, ExecWithin w round s t (price (q+1) (degree H k) (degree a.edges k)
      (Quantile.scanCost (weights a.edges k) z)) ∧
      StateWith x (Source x ω limit (a.draws + degree a.edges k)) (V.erase k) (v ∘ Pool.remove i) (a.step k z) (insert k dead)
        (H ++ batch a.edges k z) t ∧ (∀ j, j < first x → t.mem j = s.mem j) := by
  let i := Discrete.pivot q (ω q)
  let k := v i
  let z := Discrete.row ω a k
  intro _ _ _ valid
  let b := starAt ω a k
  have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
  have away : k ≠ 0 := fun e => h.ground (e ▸ hk)
  have eq := x.layout
  have bound : degree a.edges k ≤ M := fits k le
  have d : b.input.n = degree a.edges k := rfl
  have hc := h.history
  have dc := h.draws
  rw [Nat.succ_mul] at hc dc
  obtain ⟨u,chooseRun,pool,left,size,reader,mu⟩ := choose_cell (u := Discrete.ticket (ω q))
    h.header h.pool (h.tape.pick q hq) (by omega) fit
  have ru := h.rows.keep (t := u) (by omega) (fun j lo _ => mu j (by omega))
  have fu : Marked dead x.flags u := fun j => (mu _ (by omega)).trans (h.marked j)
  have pu := h.packed.keep (t := u) (by omega) (fun j lo _ => mu j (by omega))
  obtain ⟨y,project,ry,sy,ly,len,labels,wt,packed,my⟩ := projectRow_spec reader size ru fu pu
    h.edges hk (h.fresh k hk) away (by omega) (by omega) le fit z
  have ty := h.tape.keep (t := y) (fun j hj => (my j (by omega)).trans (mu j (.inl hj)))
  have fy : Marked dead x.flags y := fun j => (my _ (by omega)).trans (fu j)
  obtain ⟨d₀,g,third,hg,lg,ng,fg,out,tg,mg⟩ := sample_spec (a := a)
    ry sy (ly.trans left) len labels wt ty
    valid square fy (by omega) le fit
  have cur : cursor x + 1 = x.u := by unfold cursor; omega
  have space := h.tape.space
  have col : first x+(n+1)*M = second x := rfl
  have rg := ru.keep (t := g) (by omega) (fun j lo hi =>
    (mg j (by omega) (by omega) (by omega)).trans (my j hi))
  obtain ⟨t,fourth,ht,num,base,rows,mt⟩ := commit_spec hg lg ng out rg
    (by change H.length+degree a.edges k ≤ _; omega) (by omega) bound fit
  have low (j) (hj : j < x.flags) (ne : j ≠ cursor x) : t.mem j = u.mem j :=
    (mt j (by omega)).trans ((mg j (by omega) (by omega) (by omega)).trans (my j (by omega)))
  have pre (j) (hj : j < first x) : t.mem j = s.mem j :=
    (low j (by omega) (by omega)).trans (mu j (.inl (by omega)))
  have price_eq : price (q+1) (degree H k) (degree a.edges k)
      (Quantile.scanCost (weights a.edges k) z) =
      7+Pool.Machine.fee (q+1)+6 + (7+19*degree H k+(16+17*degree a.edges k) +
      (2+(18+Clique.Bucket.cost b) + (33*b.input.n+3+3))) := by
    unfold price Clique.Bucket.cost
    have same : Quantile.scanCost b.input.w b.input.pairs = Quantile.scanCost (weights a.edges k) z := rfl
    rw [same,d]
    omega
  refine ⟨_,(chooseRun.seq (project.seq (third.seq fourth))).mono price_eq.ge,⟨ht,
    ⟨ht.one,num,base,fun j => (low _ (by omega) (by omega)).trans (pool.labels j),pool.inj,pool.mem⟩,
    rows,fun j => (mt _ (by omega)).trans (fg j),?_,tg.keep (fun j hj => mt j (by omega)),?_,?_,?_,?_,?_⟩,pre⟩
  · refine packed.keep (by change a.draws + degree a.edges k ≤ _; omega) ?_
    intro j lo hi
    exact (mt j (by omega)).trans (mg _ (by omega) (by omega) (by omega))
  · have insert (L : Bag (n+1)) (e : live dead H = L) (t : Tape (degree L k)) :
        live (insert k dead) (H ++ batch L k t) = Elim.update L k t := by
      subst L
      exact insert_batch dead H k t
    exact insert _ h.edges z
  · intro j hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    exact fun hj => (Finset.mem_insert.mp hj).elim ne (h.fresh j mem)
  · exact fun hz => h.ground (Finset.mem_of_mem_erase hz)
  · rw [List.length_append,show (batch a.edges k z).length = degree a.edges k from List.length_ofFn]
    omega
  change a.draws + degree a.edges k + q*M ≤ _
  omega

/-- Each pair contributes two historical cells and one increment to the
draw counter. Charge the variable scans separately on this path. -/
def credit {N : ℕ} (a : Store N) := 253*a.draws
def loopTime {N : ℕ} (q : ℕ) (z : Store N) (entries : ℕ) :=
  q*(Pool.Machine.fee q+104)+2+credit z+7*entries

theorem pay_step (hk : k ∈ V) (t : Tape (degree a.edges k))
    {b e : ℕ} {z : Store (n+1)}
    (rest : b+credit (a.step k t) ≤
      19*potential (H ++ batch a.edges k t) (V.erase k) + loopTime q z e) :
    price (q+1) (degree H k) (degree a.edges k) (Quantile.scanCost (weights a.edges k) t) + b + 2 + credit a ≤
      19*potential H V + loopTime (q+1) z (Quantile.scanCost (weights a.edges k) t + e) := by
  have p := pay H k hk (batch a.edges k t)
  rw [show (batch a.edges k t).length = degree a.edges k from List.length_ofFn] at p
  have mono : Pool.Machine.fee q ≤ Pool.Machine.fee (q+1) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.clog_monotone _ (Nat.le_succ q))) _
  have := Nat.mul_le_mul_left q (Nat.add_le_add_right mono 104)
  simp only [price,loopTime,credit,Store.step,Nat.succ_mul] at rest ⊢
  omega

def loop : Block := .loop (belowLength 0 2) round

theorem loop_spec (h : StateWith x (Source x ω limit a.draws) V v a dead H s)
    (square : M*M < 2^w) (hq : q ≤ n)
    (le : a.edges.length ≤ M) (fit : x.high < 2^w) :
    let y := Discrete.path ω v a
    let z := y.1
    z.draws ≤ limit →
    ∃ t b, ExecWithin w loop s t b ∧ Header x t ∧ Packed ∅ z x.factor ((n+1)*M) t ∧
      z.draws ≤ (n+1)*M ∧ (∀ j, j < first x → t.mem j = s.mem j) ∧
      b+credit a ≤ 19*potential H V + loopTime q z y.2 := by
  intro y z valid
  dsimp only [y,z] at valid ⊢
  induction q generalizing a dead V H s with
  | zero =>
    have empty : V = ∅ := by ext k; simp [h.pool.mem]
    rw [empty] at h ⊢
    have test := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) h.header.zero h.pool.size
    refine ⟨s,2,⟨2,le_rfl,.loop_exit (test.trans (by simp))⟩,
      h.header,?_,?_,fun _ _ => rfl,?_⟩
    · rw [Discrete.path]; exact h.packed
    · simpa [Discrete.path] using h.draws
    simp [Discrete.path,loopTime]
  | succ q ih =>
    have eq := x.layout
    have test := wordLt_eval (Nat.two_pow_pos w) (by omega : q+1 < 2^w)
      h.header.zero h.pool.size
    let i := Discrete.pivot q (ω q)
    let k := v i
    let z := Discrete.row ω a k
    rw [Discrete.path] at valid
    have bound := (Discrete.draws ω (v ∘ Pool.remove i) (a.step k z)).trans valid
    obtain ⟨u,run,next,mu⟩ := round_spec h square hq le fit bound
    obtain ⟨t,b,tail,ht,out,draws,mt,cost⟩ :=
      ih next (Nat.le_of_succ_le hq) (step_size le k z) valid
    have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
    simp only [Discrete.path]
    exact ⟨t,_,.loop_iter (test.trans (by simp)) run tail,ht,out,draws,
      fun j hj => (mt _ hj).trans (mu _ hj),pay_step hk z cost⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

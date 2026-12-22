import Algorithms.Machine.Algebraic.Equality
import Algorithms.Graph.Congestion.EngineQueue

/-! A signed cancellation either pops the edge or decreases its recorded magnitude. No endpoint changes in the second case. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}

theorem residual_signs {d : ℝ} (lt : q < |d|) :
    let r := d - (if 0 < d then q else -q)
    r ≠ 0 ∧ (0 < r ↔ 0 < d) ∧ |r| = |d| - q := by
  split
  next h =>
    rw [abs_of_pos h] at lt ⊢
    have pos := sub_pos.mpr lt
    exact ⟨pos.ne',iff_of_true pos h,abs_of_pos pos⟩
  next h =>
    rw [abs_of_nonpos (le_of_not_gt h)] at lt ⊢
    have neg : d - -q < 0 := by linarith
    exact ⟨neg.ne,iff_of_false (not_lt.mpr neg.le) h,by rw [abs_of_neg neg]; ring⟩

variable [DecidableEq V]

theorem cancel_full (pool : Pool V E) (v : V) (i : E) :
    pool.cancel v i (magnitude pool i) = pool.remove v := by
  unfold Pool.cancel magnitude
  split
  next h => simp [abs_of_pos h]
  next h => simp [abs_of_nonpos (le_of_not_gt h)]

theorem cancel_partial (G : Network V E) (l : LayoutData V E) (v : V)
    (nz : pool.value i ≠ 0) (lt : q < magnitude pool i) :
    let r := pool.cancel v i q
    r.queues = pool.queues ∧ tag G l r = tag G l pool ∧
      magnitude r = Function.update (magnitude pool) i (magnitude pool i - q) := by
  obtain ⟨ne,same,val⟩ := residual_signs (d := pool.value i) lt
  simp only [Pool.cancel,ite_eq_right ne]
  refine ⟨trivial,?_,?_⟩
  · funext j
    by_cases e : j = i
    · subst j; simp [tag,ne,nz,label,headAt,same]
    simp [tag,label,headAt,e]
  funext j
  by_cases e : j = i
  · subst j; simp [magnitude,val]
  simp [magnitude,e]

def cancel : Code real 64 :=
  .branch (.test .eq ![63,61]) (.op (.store 57 59))
    (.seq (.op (.alu .sub 61 ![61,63])) (.op (.store 58 61)))

variable [Fintype V]

theorem Queues.cancel_run (ok : Queues G l pool s) (space : Space w b l)
    (top : Top G l pool v i es s) (amt : s.regs 63 = .inr q) (bd : q ≤ magnitude pool i) :
    ∃ t, ExecWithin w cancel s t 4 ∧ Queues G l (pool.cancel v i q) t ∧
      (∀ j, j < l.buckets ∨ l.stack ≤ j → t.mem j = s.mem j) ∧
      ∀ n : Fin 64, n ≠ 61 → t.regs n = s.regs n := by
  have test := eq_eval w amt top.val
  rcases bd.eq_or_lt with eq|lt
  · obtain ⟨t,e,new,fr⟩ := ok.pop space top
    rw [eq,cancel_full]
    refine ⟨t,⟨2,by decide,.branch_pos (test.trans (by simp [eq])) e⟩,new,?_,
      fun n _ => fr.reg n (by simp)⟩
    intro j hj
    have := space.pool.rows v
    exact fr.mem j (by simp; omega)
  obtain ⟨next,h⟩ := ok
  have sub := exec_sub (w := w) (dst := 61) top.val amt
  let m := s.set 61 (.inr (magnitude pool i - q))
  have st := h.keep (t := m) space.pool (fun _ _ _ => rfl)
  obtain ⟨t,e,new,fr⟩ := st.update (i := i) (ptr := 58) (src := 61) (d := magnitude pool i - q)
    space.pool top.addr rfl
  obtain ⟨queues,labels,weights⟩ := cancel_partial G l v top.nz lt
  refine ⟨t,⟨4,by decide,.branch_neg (test.trans (by simp [lt.ne])) (sub.seq e)⟩,⟨next,?_⟩,?_,?_⟩
  · rw [queues,labels,weights]; exact new
  · intro j hj
    have := space.pool.nodes i
    exact fr.mem j (by simp [BucketTable.valueAt]; omega)
  intro n hn
  rw [fr.reg n (by simp)]
  simp [m,Data.set,hn]

end GraphAlgorithms.Congestion.Network.Extractor

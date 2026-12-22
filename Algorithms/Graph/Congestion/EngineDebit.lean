import Algorithms.Machine.Algebraic.Debit
import Algorithms.Graph.Congestion.EngineSurvey

/-! Debit source and sink in separate columns. The vertices may coincide. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def pay : Code real 64 :=
  .seq (deduct 45 53 55 63 3 4) (deduct 46 54 56 63 3 4)

variable [DecidableEq V]

omit [Fintype V] in
theorem debit_eq (f : V → ℝ) (x : V) (q : ℝ) :
    debit f x q = Function.update f x (f x - q) := by
  funext v
  by_cases eq : v = x
  · subst v; simp [debit]
  simp [debit,eq,Ne.symm eq]

def paid (eng : Engine V E) (x y : V) (q : ℝ) : Engine V E :=
  {eng with supply := debit eng.supply x q, sink := debit eng.sink y q}

theorem Ready.pay (h : Ready G w b l eng idx s o) (ends : Ends l eng x y s)
    (amt : s.regs 63 = .inr q) :
    ∃ t, Exec w Extractor.pay s t 6 ∧ Ready G w b l (paid eng x y q) idx t o ∧
      (∀ i : Fin 64, i ≠ 3 → i ≠ 4 → t.regs i = s.regs i) ∧
      ∀ j ≥ l.stack, t.mem j = s.mem j := by
  have space := h.space
  have order := space.order
  have hi := space.pool.fit
  have left := space.first_range x
  have right := space.second_range y
  obtain ⟨m,e,src,fr⟩ := Column.deduct (loc := l.id) (b := l.sources) (tmp := 3) (addr := 4)
    h.supply l.inj h.fixed.supply ends.source ends.supply amt
    (show l.supply x < 2^w by omega) (by decide)
  have old : Column m l.sink Sum.inr eng.sink := by
    apply h.sink.frame fr
    intro v
    have := space.second_range v
    change l.sink v ≠ l.supply x
    omega
  obtain ⟨t,run,dst,fr'⟩ := Column.deduct (loc := l.id) (b := l.sinks) (tmp := 3) (addr := 4)
    old l.inj ((fr.reg 46 (by decide)).trans h.fixed.sink)
    ((fr.reg 54 (by decide)).trans ends.target) ((fr.reg 56 (by decide)).trans ends.sink)
    ((fr.reg 63 (by decide)).trans amt) (show l.sink y < 2^w by omega) (by decide)
  have keep (i : Fin 64) (hi : i ≠ 3) (hj : i ≠ 4) : t.regs i = s.regs i :=
    (fr'.reg i (by simp [hi,hj])).trans (fr.reg i (by simp [hi,hj]))
  have mem (j : ℕ) (hj : j ≠ l.supply x) (hk : j ≠ l.sink y) : t.mem j = s.mem j :=
    (fr'.mem j hk).trans (fr.mem j hj)
  have rest (j) (hj : l.buckets ≤ j) : t.mem j = s.mem j := mem j (by omega) (by omega)
  refine ⟨t,e.seq run,⟨space,external h.forest (fun j hj => mem j (by omega) (by omega)) ?_,
    h.fixed.keep (fun i hi => keep i (by omega) (by omega)),?_,?_,
    h.queues.keep space (fun j lo _ => rest j lo),
    h.active.keep (keep 49 (by decide) (by decide)) (fun j lo _ => rest j (by omega)),h.bound,
    (keep 50 (by decide) (by decide)).trans h.output,h.low⟩,keep,fun j hj => rest j (by omega)⟩
  · intro i hi
    unfold reserved at hi
    exact keep i (by omega) (by omega)
  · simp only [paid,debit_eq]
    apply src.frame fr'
    intro v
    have := space.first v
    change l.supply v ≠ l.sink y
    omega
  simp only [paid,debit_eq]; exact dst

end GraphAlgorithms.Congestion.Network.Extractor

import Algorithms.Machine.Algebraic.Vector
import Algorithms.Graph.Congestion.EngineStep

/-! The controller tests the source stack. The proof uses a decreasing credit bound. The RAM receives no fuel or event stream. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def extract : Code real 64 := .loop (belowLength 48 49) step

def time (b d j : ℕ) := 2+(allowance b + 26)*d + (Machine.stepCost b+2)*j

structure Complete (w b : ℕ) (l : LayoutData V E) (o : ℕ) (s t : State) (z : Transfers V) : Prop where
  run : ExecWithin w extract s t (time b z.charge z.splices)
  endAt : t.regs 50 = .inl (o + 3*z.entries.length)
  result : OutputsSlice t.mem o (shipments l z.entries)
  frame : ∀ j, l.output ≤ j → j < o → t.mem j = s.mem j

variable {out : EngineStep V E} {z : Transfers V}

theorem Ready.test (h : Ready G w b l eng idx s o) :
    (belowLength 48 49 : Cond real 64).eval w s = some (decide (0 < eng.active.length)) := by
  have space := h.space
  have bound := h.bound
  have := space.work
  have := space.cuts.trans_lt space.fit
  exact (wordLt_eval (by omega : l.stack < 2^w) (by omega : l.stack+eng.active.length < 2^w)
    h.fixed.stack h.active.cursor).trans (by simp)

theorem Ready.stop (h : Ready G w b l eng idx s o) (eq : eng.active = []) :
    Complete w b l o s s ⟨[],0,0⟩ := by
  exact ⟨.loop_exit (h.test.trans (by simp [eq])),h.output,by simp [shipments,OutputsSlice],
    fun _ _ _ => rfl⟩

omit [Fintype V] in
theorem time_add (b c d i j : ℕ) :
    stepCost b c i + time b d j + 2 ≤ time b (d+1+c) (i+j) := by
  unfold stepCost time fee allowance
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

theorem Ready.iter (h : Ready G w b l eng idx s o) (eq : eng.active = x::xs)
    (run : ExecWithin w step s t (stepCost b out.cuts out.splices))
    (outcome : Performed G w b l out s t o)
    (tail : Complete w b l (o+3*out.transfer.toList.length) t u z) :
    Complete w b l o s u (out.collect z) := by
  have pos := h.test.trans (by simp [eq] : some (decide (0 < eng.active.length)) = some true)
  refine ⟨(Cslib.Program.ExecWithin.loop_iter pos run tail.run).mono (time_add ..),?_,?_,?_⟩
  · rw [tail.endAt]
    simp [EngineStep.collect,Nat.mul_add,Nat.add_assoc]
  · rw [EngineStep.collect,shipments,List.flatMap_append]
    apply joinSlices
    · intro i hi
      change i < (shipments l out.transfer.toList).length at hi
      have len := hi
      rw [shipments_length] at len
      exact (tail.frame (o+i) (h.low.trans (Nat.le_add_right ..)) (by omega)).trans
        (outcome.result i hi)
    change OutputsSlice _ (o+(shipments l out.transfer.toList).length) _
    rw [shipments_length]
    exact tail.result
  exact fun j lo hi => (tail.frame j lo (by omega)).trans (outcome.frame j lo hi)

variable [DecidableEq V] [Fintype E]

theorem extract_spec (h : Ready G w b l eng eng.index s o) (ok : G.Running eng f F D)
    (n : ℕ) (enough : fuel eng f F ≤ n) (fit : o+3*n < 2^w) :
    ∃ t, Complete w b l o s t (G.drain b (Fintype.card V) n eng) := by
  induction n generalizing eng f F D s o with
  | zero =>
    have no : (live eng.supply).card = 0 := by unfold fuel credit pending at enough; omega
    have empty := no_supply (Finset.card_eq_zero.mp no)
    have done : eng.active = [] := by
      cases eq : eng.active with
      | nil => rfl
      | cons x xs => exact (((ok.list.mem x).mp (by simp [eq])) (empty x)).elim
    exact ⟨s,h.stop done⟩
  | succ n ih =>
    rw [Network.drain]
    cases eq : eng.active with
    | nil =>
      have stop : G.phase eng b (Fintype.card V) = none := by simp [phase,eq]
      rw [stop]
      exact ⟨s,h.stop eq⟩
    | cons x xs =>
      obtain ⟨out,t,choice,run,ans⟩ := step_spec h ok eq (by omega)
      have follows := ok.phase h.space.size
      rw [choice] at follows ⊢
      change G.Advances eng f F D b out at follows
      obtain ⟨g,T,L,ready,dec,_⟩ := follows.step
      have count : out.transfer.toList.length ≤ 1 := by cases out.transfer <;> simp
      obtain ⟨u,tail⟩ := ih ans.ready ready (by omega) (by omega)
      exact ⟨u,h.iter eq run ans tail⟩

end GraphAlgorithms.Congestion.Network.Extractor

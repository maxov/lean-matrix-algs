import Algorithms.Graph.DynamicForest.PathRemove

/-! The cleanup loop tests the work stack and the returned child address. Neither the cuts nor their count are inputs. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}
open RAMLib.Algebraic (belowLength wordLt_eval)
variable {base o : ℕ} {xs : List V} {u y : V}
variable {stop : ℕ} {c : Cleaned V} {m : Bank}

def cleanupStep : Code real 45 :=
  .seq search (.branch (belowLength 0 16) remove (.op (.alu .wordSub 43 ![43,1])))

def cleanup : Code real 45 := .loop (belowLength 42 43) cleanupStep

def cleanupCost (b queries splices : ℕ) :=
  2 + (adjustCost b + 44)*queries + (stepCost b+2)*splices

structure Done (w b : ℕ) (a : Layout V) (p base stop o : ℕ) (z : Bank) (c : Cleaned V)
    (t : Bank) : Prop where
  run : ExecWithin w cleanup z t (cleanupCost b c.queries c.splices)
  work : Work w b a p base (o+c.removed.length) c.index t []
  cuts : OutputsSlice t.mem o (c.removed.map (leaf a))
  frame : ∀ j, endLinks a p ≤ j → (j < base ∨ stop ≤ j) →
    (j < o ∨ o+c.removed.length ≤ j) → t.mem j = z.mem j

theorem Work.done (h : Work w b a p base o idx z []) (fit : base < 2^w) :
    Done w b a p base stop o z ⟨idx,[],0,0⟩ z := by
  have test := wordLt_eval fit fit h.start (show z.regs 43 = .inl base from h.stack.cursor)
  exact ⟨.loop_exit (test.trans (by simp)),h,by simp [OutputsSlice],fun _ _ _ _ => rfl⟩

theorem Work.test (h : Work w b a p base o idx z (x::xs))
    (fit : base+xs.length+1 < 2^w) : (belowLength 42 43 : Cond real 45).eval w z = some true := by
  have pos : base < base+(x::xs).length := by simp
  exact (wordLt_eval (by omega : base < 2^w) (by simp; omega : base+(x::xs).length < 2^w)
    h.start h.stack.cursor).trans (by simp)

theorem Done.skip {t' : Bank} {next : Index V} (tail : Done w b a p base stop o m c z')
    (h : Work w b a p base o idx z (x::xs)) (fit : base+xs.length+1 < 2^w)
    (run : ExecWithin w search z t' (sendCost b n + 9))
    (mid : Work w b a p base o next t' (x::xs)) (miss : t'.regs 16 = .inl 0)
    (mem : ∀ j ≥ endLinks a p, t'.mem j = z.mem j)
    (drop : Exec (M := real) w (.op (.alu .wordSub 43 ![43,1])) t' m 1) (same : m.mem = t'.mem) :
    Done w b a p base stop o z (c.skip n) z' := by
  have cmp := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) mid.stored.zero miss
  have step : ExecWithin w cleanupStep z m (sendCost b n + 9 + (1+2)) :=
    run.seq (.branch_neg (cmp.trans (by simp)) drop.within)
  refine ⟨(Cslib.Program.ExecWithin.loop_iter (h.test fit) step tail.run).mono ?_,
    tail.work,tail.cuts,?_⟩
  · simp only [Cleaned.skip,cleanupCost,sendCost,cost,Nat.mul_add,Nat.mul_one]; omega
  intro j hj lo hi
  exact (tail.frame j hj lo hi).trans ((congrFun same j).trans (mem j hj))


theorem Done.cut {t' : Bank} {next : Index V} {j : ℕ}
    (tail : Done w b a p base stop (o+1) m c z')
    (h : Work w b a p base o idx z (x::xs)) (room : base+(x::xs).length < stop)
    (order : stop ≤ o) (fit : o < 2^w)
    (run : ExecWithin w search z t' (sendCost b n + 9))
    (mid : Work w b a p base o next t' (x::xs)) (hit : t'.regs 16 = .inl (a.addr 0 u))
    (mem : ∀ j ≥ endLinks a p, t'.mem j = z.mem j)
    (edit : ExecWithin w remove t' m (cost b j + 11))
    (key : m.mem o = leaf a u)
    (fr : ∀ i, endLinks a p ≤ i → i ≠ base+(x::xs).length → i ≠ o → m.mem i = t'.mem i) :
    Done w b a p base stop o z (c.cut u (n+j)) z' := by
  have pos : 0 < a.addr 0 u := a.positive.trans_le (Nat.le_add_right _ _)
  have bd : a.addr 0 u < 2^w := mid.stored.space.bound (some u)
  have cmp := wordLt_eval (Nat.two_pow_pos w) bd mid.stored.zero hit
  have step : ExecWithin w cleanupStep z m (sendCost b n + 9 + (cost b j + 11 + 1)) :=
    run.seq (.branch_pos (cmp.trans (by simp [pos])) edit)
  have len : o+(c.cut u (n+j)).removed.length = o+1+c.removed.length := by
    simp only [Cleaned.cut,List.length_cons]; omega
  have low := h.sep
  rw [List.length_cons] at room
  refine ⟨(Cslib.Program.ExecWithin.loop_iter (h.test (by omega)) step tail.run).mono ?_,
    ?_,?_,?_⟩
  · simp only [Cleaned.cut,cleanupCost,sendCost,cost,Nat.mul_add,Nat.mul_one]; omega
  · rw [len]; exact tail.work
  · rw [Cleaned.cut,List.map_cons,outputsSlice_cons]
    exact ⟨(tail.frame o (by omega) (by omega) (by omega)).trans key,tail.cuts⟩
  intro i hi lo far
  rw [len] at far
  exact (tail.frame i hi lo (by omega)).trans ((fr i hi (by simp; omega) (by omega)).trans (mem i hi))

end GraphAlgorithms.DynamicForest.Machine

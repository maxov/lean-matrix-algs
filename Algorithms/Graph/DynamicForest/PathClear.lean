import Algorithms.Graph.DynamicForest.PathCleanup

/-! Run cleanup through termination. The fuel in the reference function is used only for induction. -/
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

variable [Fintype V]

theorem cleanup_spec (h : Work w b a p base o idx z xs)
    (root : Rooted P) (ok : idx.Valid P D f) (size : Fintype.card V < 2^b)
    (pos : Nonnegative P f) (cover : Pending P f xs)
    (fuel : xs.length + 2*(zeros P f).card ≤ n)
    (room : base+xs.length+(zeros P f).card ≤ stop) (order : stop ≤ o)
    (fit : o+(zeros P f).card < 2^w) :
    ∃ t, Done w b a p base stop o z (clean b (Fintype.card V) n idx xs) t := by
  induction n generalizing P D idx xs z o with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨_,h.done (by omega)⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨_,h.done (by omega)⟩
    | cons x xs =>
      simp only [List.length_cons] at fuel room
      let e := idx.view b (Fintype.card V) x
      obtain ⟨m,run,mid,child,parent,mem⟩ := h.search root ok size pos (by omega)
      obtain ⟨ready,best,_⟩ := ok.inspect root size pos x
      have pick := zeroChild_spec best ok.parent pos
      change m.regs 16 = .inl (ref a ((found idx e).map Prod.fst)) at child
      change m.regs 18 = .inl (ref a ((found idx e).map Prod.snd)) at parent
      rw [clean]
      dsimp only
      cases eq : zeroChild idx.up (drain (idx.view b (Fintype.card V) x) 0).before with
      | none =>
        rw [eq] at pick
        rw [show found idx e = none from eq] at child
        obtain ⟨d,drop,next,same⟩ := mid.discard (by omega)
        obtain ⟨t,tail⟩ := ih next root ready pos (cover.skip pick) (by omega) (by omega) order fit
        exact ⟨t,tail.skip h (by omega) run mid child mem drop same⟩
      | some pair =>
        obtain ⟨u,v⟩ := pair
        rw [eq] at pick
        rw [show found idx e = some (u,v) from eq] at child parent
        obtain ⟨edge,zero⟩ := pick
        have step := DynamicForest.detach root edge
        have dec := step.zeros_eq zero
        obtain ⟨valid,_⟩ := ready.cut step size
        have positive : Nonnegative ((Event.cut u v).next P) f :=
          fun _ _ m => pos (step.old m)
        obtain ⟨d,edit,next,key,fr⟩ := mid.remove (u := u) (v := v) root ready size child parent
          (by simp; omega) (by omega)
        obtain ⟨t,tail⟩ := ih next step.before valid positive (cover.cut step)
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
          (by omega) (by omega)
        exact ⟨t,tail.cut h (by simp; omega) order (by omega) run mid child mem edit key fr⟩

end GraphAlgorithms.DynamicForest.Machine

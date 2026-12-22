import Algorithms.Graph.DynamicForest.PathReply

/-! Run a uniform program over a legal event stream. Its answers are exactly those from indexed replay. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open RAMLib.Registers
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {e : Event V} {es : List (Event V)}
variable {z u : Bank} {i stop o : ℕ}

def batch : Code real 45 := .loop (RAMLib.Algebraic.belowLength 42 43) body

def batchCost (b n splices : ℕ) := 2 + 17*n + (stepCost b+2)*splices

def replies (a : Layout V) (ys : List (Option V)) : List (ℕ ⊕ ℝ) :=
  ys.map (fun y => .inl (ref a y))

variable [Fintype V]

theorem batch_spec (legal : Legal P es) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b) (stream : Stream w b a p idx z i stop o es) :
    let out := execute b (Fintype.card V) idx es
    ∃ t, ExecWithin w batch z t (batchCost b es.length out.2) ∧
      OutputsSlice t.mem o (replies a out.1) ∧ t.regs 43 = .inl stop ∧
      ∀ j, endLinks a p ≤ j → j < o → t.mem j = z.mem j := by
  induction es generalizing P D idx z i o with
  | nil =>
    have eq : i = stop := by simpa using stream.count
    subst i
    have lt := stream.order.trans_lt ((Nat.le_add_right ..).trans_lt stream.fit)
    have test := RAMLib.Algebraic.wordLt_eval lt lt stream.rs stream.endAt
    exact ⟨z,.loop_exit (test.trans (by simp)),by simp [execute,replies,OutputsSlice],
      stream.endAt,fun _ _ _ => rfl⟩
  | cons e es ih =>
    have lt := stream.order.trans_lt ((Nat.le_add_right ..).trans_lt stream.fit)
    have hi := stream.count
    rw [List.length_cons,Nat.mul_succ] at hi
    have test := RAMLib.Algebraic.wordLt_eval (by omega : i < 2^w) lt stream.rs stream.endAt
    obtain ⟨y,run,after,cell,fr⟩ := stream.body_spec legal.rooted ok size
    obtain ⟨parent,pref⟩ := legal.update ok
    have cover := (expose_spec legal.rooted ok.pref ok.paths size ok.parent e.focus).covers
    obtain ⟨t,tail,ans,endAt,frame⟩ := ih legal.tail ⟨parent,cover,pref⟩ after
    have bound : endLinks a p ≤ o := stream.sep.trans (by have := stream.order; omega)
    let q := expose idx.up b (Fintype.card V) idx.paths e.focus
    let rest := execute b (Fintype.card V) ⟨e.update idx.up,q.store⟩ es
    refine ⟨t,(Cslib.Program.ExecWithin.loop_iter
      (test.trans (by simp [show i < stop by omega])) run tail).mono ?_,?_,endAt,?_⟩
    · change cost b q.splices + 13 + batchCost b es.length rest.2 + 2 ≤
        batchCost b (es.length+1) (q.splices+rest.2)
      unfold cost batchCost
      rw [Nat.mul_add (stepCost b+2)]; omega
    · rw [execute,replies,List.map_cons,outputsSlice_cons]
      exact ⟨(frame o bound (by omega)).trans cell,ans⟩
    intro j lo low
    exact (frame j lo (by omega)).trans (fr j lo (by omega))

theorem replies_length (b : ℕ) (a : Layout V) (idx : Index V) (es : List (Event V)) :
    (replies a (execute b (Fintype.card V) idx es).1).length = es.length := by
  induction es generalizing idx with
  | nil => rfl
  | cons e es ih =>
    rw [execute,replies,List.map_cons,List.length_cons,List.length_cons]
    exact congrArg Nat.succ (ih _)

end GraphAlgorithms.DynamicForest.Machine

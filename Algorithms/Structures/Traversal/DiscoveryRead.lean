module
public import Algorithms.Structures.Traversal.Discovery

/-! Read a pending record and replace its head with the successor if present. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Discovery
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {V α β : Type} {w n p : ℕ} {s t u : Data real 24}
variable {P : Search V α β} {l : Layout V α β} {A : Finset V}
    {x : α} {xs hs : List α} {ys : List (ℕ ⊕ ℝ)}

def unpack : Code real 24 :=
  .seq (Stack.peek 4 1 13) <| .seq (.op (.alu .wordSub 4 ![4,1]))
    (Record.read 13 1 [14,16,8,9,10,11])

def fetch : Code real 24 := .seq unpack (Stack.pushLink 4 1 14)

def reads : Set (Fin 24) := {4,8,9,10,11,13,14,16}

structure Loaded (P : Search V α β) (l : Layout V α β) (x : α) (s : Data real 24) : Prop where
  flagAt : s.regs 16 = .inl (flag (P.report x))
  vertex : s.regs 8 = .inl (l.index (P.target x))
  values : ([8,9,10,11] : List (Fin 24)).map s.regs = item P l x

theorem Loaded.keep (h : Loaded P l x s) (eq : ∀ i : Fin 24, i ∈ ({8,9,10,11,16} : Set _) →
    t.regs i = s.regs i) : Loaded P l x t := by
  refine ⟨(eq _ (by decide)).trans h.flagAt,(eq _ (by decide)).trans h.vertex,?_⟩
  rw [← h.values]
  exact List.map_congr_left (fun i hi => eq i (by simp at hi ⊢; tauto))

theorem unpack_spec (fit : Fits P l w) (h : Fixed P l s) (st : StackAt l (x::hs) s)
    (room : l.stack+hs.length+1 ≤ l.table) :
    ∃ t, Exec w unpack s t 15 ∧ StackAt l hs t ∧ Loaded P l x t ∧
      t.regs 14 = .inl (Stack.link l.addr (l.next x)) ∧ Frame (M := real) reads ∅ s t := by
  have bound := (room.trans fit.endAt).trans_lt fit.bound
  obtain ⟨u,peek,ptr,top,a⟩ := Stack.Holds.peek (i := 13) st h.one (by decide) bound
    (decide_eq_true (fit.addr x).2)
  obtain ⟨v,drop,rest,b⟩ := top.drop ((a.reg 1 (by decide)).trans h.one) bound
  have start : v.regs 13 = .inl (l.addr x) := (b.reg _ (by decide)).trans ptr
  have one := (b.reg 1 (by decide)).trans ((a.reg 1 (by decide)).trans h.one)
  have input := (h.table x).frame (t := v) (fun _ _ _ => congrFun (b.mem_eq.trans a.mem_eq) _)
  obtain ⟨t,run,_,vals,reg,mem⟩ := Record.read_spec [14,16,8,9,10,11] start one (by decide)
    (by decide) (by decide) (by decide) ((fit.loc x).2.2.trans_lt fit.bound)
    (by simp [row,item,fit.len]) input (fit.row_valid x)
  simp only [row,List.map_cons,List.cons.injEq] at vals
  have data : ([8,9,10,11] : List (Fin 24)).map t.regs = item P l x := vals.2.2
  have idx := data
  simp only [List.map_cons,item,List.cons.injEq] at idx
  refine ⟨t,peek.seq (drop.seq run),rest.keep (reg _ (by decide) (by decide))
    (fun _ _ _ => congrFun mem _),⟨vals.2.1,idx.1,data⟩,vals.1,?_,
    fun j _ => (congrFun mem j).trans ((b.mem _ (by simp)).trans (a.mem _ (by simp)))⟩
  intro j hj
  simp [reads] at hj
  exact (reg _ hj.2.2.2.2.2.1 (by simp [hj])).trans ((b.reg _ hj.1).trans (a.reg _ hj.2.2.2.2.2.1))

theorem fetch_spec (fit : Fits P l w) (h : Fixed P l s) (st : StackAt l (x::hs) s)
    (room : l.stack+hs.length+1 ≤ l.table) :
    ∃ t, ExecWithin w fetch s t 18 ∧ StackAt l (Search.push (l.next x) hs) t ∧
      Loaded P l x t ∧ Frame (M := real) reads (Set.Ico l.stack l.table) s t := by
  obtain ⟨u,run,rest,load,ptr,fr⟩ := unpack_spec fit h st room
  have bound := (room.trans fit.endAt).trans_lt fit.bound
  obtain ⟨t,ex,out,e⟩ := Stack.Holds.pushLink (x := l.next x) rest
    ((fr.reg 1 (by unfold reads; decide)).trans h.one) (by decide) (by decide) ptr
    (by cases l.next x <;> simp [Search.push] <;> omega) fit.one fit.addr
  refine ⟨_,run.within.seq ex,out,load.keep ?_,(fr.mono (by exact Set.Subset.rfl)
    (Set.empty_subset _)).trans (e.mono ?_ ?_)⟩
  · intro i hi
    exact e.reg _ (by simp at hi ⊢; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide)
  · simp [reads]
  simp; omega

end RAMLib.Algebraic.Discovery

import Algorithms.Laplacian.Schur.Coalesce.Input

namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {w n m r c v p q : ℕ} {s t : D} {G : Graph n m}

abbrev cols (q B : ℕ) := q+1+B+1
abbrev vals (q B : ℕ) := cols q B+B+1
abbrev limit (q B : ℕ) := vals q B+B

structure Slots (n q : ℕ) (s : D) : Prop extends Bounds s (n*n) where
  start : s.regs 4 = .inl (q-n*n)
  row : s.regs 12 = .inl (q+1)
  col : s.regs 13 = .inl (cols q (n*n))
  dim : s.regs 15 = .inl n
  ret : s.regs 18 = .inl q
  zero : s.regs 19 = .inr 0
  val : s.regs 20 = .inl (vals q (n*n))

abbrev Saved (j : Reg) := Protected j ∧ j ≠ 16

theorem Slots.keep (h : Slots n q s) (same : ∀ j, Saved j → t.regs j = s.regs j) :
    Slots n q t := by
  obtain ⟨⟨a,b⟩,c,d,e,f,g,k,l⟩ := h
  constructor
  · constructor <;> rwa [same _ (by decide)]
  all_goals rwa [same _ (by decide)]

structure Stored (q : ℕ) (l : Bag n) (s : D) : Prop where
  count : s.regs 16 = .inl l.length
  data : COO.Arrays s (q+1) (cols q (n*n)) (vals q (n*n)) (graph l).coords

variable {l : Bag n}

theorem Stored.keep (h : Stored q l s) (cnt : t.regs 16 = s.regs 16) (mem : t.mem = s.mem) :
    Stored q l t :=
  ⟨cnt.trans h.count,⟨fun i => (congrFun mem _).trans (h.data.row i),
    fun i => (congrFun mem _).trans (h.data.col i),fun i => (congrFun mem _).trans (h.data.weight i)⟩⟩

def push : Block := .seq (storeAt 9 10 12 16) <| .seq (storeAt 11 10 13 16) <|
  .seq (storeAt 8 10 20 16) (.op (.alu .wordAdd 16 ![16,1]))

theorem push_spec (h : Slots n q s) (old : Stored q l s) (e : Edge n)
    (left : s.regs 9 = .inl e.a.val) (right : s.regs 11 = .inl e.b.val) (wt : s.regs 8 = .inr e.w)
    (cap : l.length < n*n) (wide : n < 2^w) (fit : limit q (n*n) < 2^w) :
    ∃ t, Exec w push s t 7 ∧ Stored q (l++[e]) t ∧ t.regs 3 = s.regs 3 ∧
      (∀ j, Saved j → t.regs j = s.regs j) ∧ (∀ j, j < q → t.mem j = s.mem j) := by
  let a := q+1
  let b := cols q (n*n)
  let c := vals q (n*n)
  have eq : b = a+n*n+1 ∧ c = b+n*n+1 ∧ limit q (n*n) = c+n*n := ⟨rfl,rfl,rfl⟩
  have table : COO.Arrays (((s.write (a+l.length) (.inl e.a.val)).write
      (b+l.length) (.inl e.b.val)).write (c+l.length) (.inr e.w)) a b c (graph (l++[e])).coords := by
    constructor <;> intro j
    all_goals
      obtain ⟨j,hj⟩ := j
      simp only [List.length_append,List.length_singleton] at hj
      by_cases hj' : j < l.length
      · have x := old.data.row ⟨j,hj'⟩
        have y := old.data.col ⟨j,hj'⟩
        have z := old.data.weight ⟨j,hj'⟩
        simp only [Data.write,Graph.coords,graph,List.get_eq_getElem,
          List.getElem_append_left hj',Function.update_apply]
        split_ifs <;> first | omega | assumption
      · have je : j = l.length := by omega
        subst j
        simp [Data.write,Graph.coords,graph,show a ≠ b by omega,show b ≠ c by omega,show a ≠ c by omega]
  refine ⟨_,thenDo 5 (exec_storeWordAt h.row old.count (by omega) (by decide) left (e.a.isLt.trans wide)) <|
    thenDo 3 (exec_storeWordAt (a := b) (i := l.length) (j := e.b.val)
      (by exact h.col) (by exact old.count) (by omega) (by decide) (by exact right) (e.b.isLt.trans wide)) <|
    thenDo 1 (exec_storeFieldAt (a := c) (i := l.length) (x := e.w)
      (by exact h.val) (by exact old.count) (by omega) (by decide) (by exact wt))
      (exec_wordAdd (u := l.length) (v := 1) (by exact old.count) (by exact h.one) (by omega)),
    ⟨by rw [List.length_append,List.length_singleton]; rfl,⟨table.row,table.col,table.weight⟩⟩,rfl,?_,?_⟩
  · intro j hj
    have ne := (protected_ne hj.1).2.2.2.1
    simp [Data.set,Data.write,ne,hj.2]
  intro j hj
  simp [Data.write,Data.set,show j ≠ q+1+l.length by omega,show j ≠ b+l.length by omega,
    show j ≠ c+l.length by omega]

end
end GraphAlgorithms.Coalesce

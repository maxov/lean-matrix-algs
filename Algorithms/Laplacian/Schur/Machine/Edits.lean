import Algorithms.Laplacian.Schur.Machine.Row
import Algorithms.Solvers.Factorization.Pass

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

/-- Each growing array has capacity n². The final pass compacts the arrays
and fills in the length headers before the first query. -/
abbrev rows (p n : ℕ) := finish p n+1
abbrev cols (p n : ℕ) := rows p n+n*n+1
abbrev vals (p n : ℕ) := cols p n+n*n+1
abbrev limit (p n : ℕ) := vals p n+n*n+1+n

structure Slots (n p : ℕ) (s : D) : Prop extends Row n p s where
  dst : s.regs 12 = .inl (rows p n)
  input : s.regs 13 = .inl (cols p n)
  value : s.regs 20 = .inl (vals p n)

theorem Slots.keep (h : Slots n p s) (save : ∀ j, Protected j → j ≠ 4 → j ≠ 17 →
    j ≠ 16 → j ≠ 21 → j ≠ 22 → t.regs j = s.regs j) : Slots n p t := by
  obtain ⟨row,dst,input,value⟩ := h
  refine ⟨row.keep save,?_,?_,?_⟩ <;> rw [save] <;> first | assumption | decide

structure Table (p : ℕ) (l : List (Edit n)) (s : D) : Prop where
  count : s.regs 16 = .inl l.length
  data : COO.Arrays s (rows p n) (cols p n) (vals p n) (entries l)

theorem Table.keep (h : Table p l s) (cnt : t.regs 16 = s.regs 16)
    (same : ∀ j, rows p n ≤ j → t.mem j = s.mem j) : Table p l t := by
  refine ⟨cnt.trans h.count,⟨?_,?_,?_⟩⟩
  · exact fun i => (same _ (by omega)).trans (h.data.row i)
  · exact fun i => (same _ (by unfold cols; omega)).trans (h.data.col i)
  · exact fun i => (same _ (by unfold vals cols; omega)).trans (h.data.weight i)

/-- Append at three distinct addresses, without disturbing the live prefix. -/
theorem append_cells (h : COO.Arrays s r c v (entries l)) (e : Edit n)
    (rc : r+l.length < c) (cv : c+l.length < v) :
    COO.Arrays (((s.write (r+l.length) (.inl e.dst.val)).write
      (c+l.length) (.inl e.src.val)).write (v+l.length) (.inr e.weight)) r c v
      (entries (l++[e])) := by
  constructor <;> intro j
  all_goals
    obtain ⟨j,hj⟩ := j
    simp only [List.length_append,List.length_singleton] at hj
    by_cases hj' : j < l.length
    · have old := h.row ⟨j,hj'⟩
      have old' := h.col ⟨j,hj'⟩
      have old'' := h.weight ⟨j,hj'⟩
      simp only [Data.write,entries,List.get_eq_getElem,List.getElem_append_left hj',
        Function.update_apply]
      split_ifs <;> first | omega | assumption
    · have eq : j = l.length := by omega
      subst j
      simp [Data.write,entries,show r ≠ c by omega,show c ≠ v by omega,show r ≠ v by omega]

def push : Block := .seq (storeAt 3 10 12 16) <| .seq (storeAt 17 10 13 16) <|
  .seq (storeAt 8 10 20 16) (.op (.alu .wordAdd 16 ![16,1]))

def emit : Block := .branch (.test .lt ![9,10]) push .skip

theorem emit_spec (h : Network A) (ptr : Slots n p s) (table : Table p l s)
    (idx : s.regs 17 = .inl k.val) (cur : s.regs 3 = .inl i.val)
    (x : s.regs 9 = .inr (A i k)) (zero : s.regs 10 = .inr 0)
    (y : s.regs 8 = .inr (mult A k i)) (cap : l.length < n*n) (room : limit p n < 2^w) :
    ∃ t, ExecWithin w emit s t 8 ∧ Table p (l++(record A k i).toList) t ∧
      (∀ j : Reg, j ≠ 10 → j ≠ 16 → t.regs j = s.regs j) ∧
      (∀ a, a < rows p n ∨ limit p n ≤ a → t.mem a = s.mem a) := by
  have test := lt_eval w x zero
  by_cases lt : A i k < 0
  · have ne : i ≠ k := by rintro rfl; exact (h.diag _).not_gt lt
    let e : Edit n := ⟨i,k,mult A k i,ne⟩
    have recEq : record A k i = some e := by simp [record,ne,lt.ne,e,coeff,mult,neg_div]
    have rc : cols p n = rows p n+n*n+1 := rfl
    have cv : vals p n = cols p n+n*n+1 := rfl
    have len : limit p n = vals p n+n*n+1+n := rfl
    have step : ∃ t, Exec w push s t 7 ∧ Table p (l++[e]) t ∧
        (∀ j : Reg, j ≠ 10 → j ≠ 16 → t.regs j = s.regs j) ∧
        (∀ a, a < rows p n ∨ limit p n ≤ a → t.mem a = s.mem a) := by
      unfold push
      refine ⟨_,thenDo 5 (exec_storeWordAt ptr.dst table.count (by omega) (by decide) cur (by omega)) <|
        thenDo 3 (exec_storeWordAt (a := cols p n) (i := l.length) (by exact ptr.input)
          (by exact table.count) (by omega) (by decide) (j := k.val) (by exact idx) (by omega)) <|
        thenDo 1 (exec_storeFieldAt (a := vals p n) (i := l.length) (by exact ptr.value)
          (by exact table.count) (by omega) (by decide) (x := mult A k i) (by exact y))
          (exec_wordAdd (u := l.length) (v := 1) (by exact table.count) (by exact ptr.one)
            (by omega)),⟨?_,?_⟩,?_,?_⟩
      · simp [Data.set]
      · have done := append_cells table.data e (by omega) (by omega)
        exact ⟨done.row,done.col,done.weight⟩
      · intro j a b; simp [Data.set,Data.write,a,b]
      · intro a ha
        simp [Data.set,Data.write,show a ≠ rows p n+l.length by omega,
          show a ≠ cols p n+l.length by omega,show a ≠ vals p n+l.length by omega]
    obtain ⟨t,run,done,keep,frame⟩ := step
    rw [recEq]
    have branch : Exec w emit s t 8 := .branch_pos (test.trans (by simp [lt])) run
    exact ⟨_,branch.within,done,keep,frame⟩
  have empty : record A k i = none := by
    by_cases eq : i = k
    · simp [record,eq]
    simp [record,eq,le_antisymm (h.off _ _ eq) (le_of_not_gt lt)]
  rw [empty,Option.toList_none,List.append_nil]
  have skip : Exec w emit s s 2 := .branch_neg (test.trans (by simp [lt])) .skip
  exact ⟨s,skip.within.mono (by decide),table,fun _ _ _ => rfl,fun _ _ => rfl⟩

end
end GraphAlgorithms.Schur.Machine

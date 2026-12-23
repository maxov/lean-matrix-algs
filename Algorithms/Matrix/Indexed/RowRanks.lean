import Algorithms.Matrix.Indexed.RowHistogram
import Algorithms.Structures.Traversal.Rank

/-! Number the occupied, non-full groups of all rows in one pass
over their histograms. Gather the ranks back to each occurrence,
using the number of accepted groups as a common sentinel. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.RowHistogram
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Kernel RAMLib RAMLib.Algebraic
variable {k n p q r w c : ℕ} {s : D} (labels : Fin (k*n) → Fin n)

def lookup : Block :=
  .seq locate <| .seq (loadAt 8 10 7 9)
    (.branch (belowLength 13 8) (.op (.copy 8 13)) .skip)

theorem gather (h : Bounds s (k*n)) (src : s.regs 5 = .inl p)
    (tab : s.regs 7 = .inl q) (dst : s.regs 4 = .inl r)
    (cols : s.regs 15 = .inl n) (num : s.regs 13 = .inl c) (data : Indices s p labels)
    (rank : Fin (k*n) → ℕ) (small : ∀ i, rank i ≤ k*n)
    (cell : ∀ i : Fin (k*n), s.mem (q+i.val) = .inl (rank i))
    (wide : n < 2^w) (bound : c ≤ k*n) (safe : p+k*n ≤ q) (room : q+k*n < 2^w)
    (gap : r+k*n ≤ q) (next : p+k*n ≤ r ∨ r ≤ p) :
    ∃ t, Exec w (update lookup) s t (1+(k*n*14+2)) ∧
      Writes w (update lookup) s r (k*n) ∧
      (∀ i : Fin (k*n), t.mem (r+i.val) = .inl (min c (rank (key labels i)))) ∧
      Keep s t ∧ Outside s t r (k*n) := by
  apply updateCells_spec (b := 9) (z := fun i => .inl (min c (rank (key labels i))))
    (fun i => decide_eq_true (by omega : min c (rank (key labels i)) < 2^w))
    h dst (by omega) (by omega) rfl
  intro i d a
  obtain ⟨v,run,out,idx,keep,eq⟩ := locate_spec labels i a.idx
    ((a.keep 5 (by decide)).trans src) ((a.keep 15 (by decide)).trans cols) wide (by omega)
    ((a.rest _ (by omega)).trans (data i))
  let j := key labels i
  have fit := small j
  have addr := (keep 7 (by decide)).trans ((a.keep 7 (by decide)).trans tab)
  have read := exec_loadWordAt (dst := 8) (tmp := 10) addr out (by omega : q+j.val < 2^w)
    (by omega : rank j < 2^w) ((congrFun eq _).trans ((a.rest _ (by omega)).trans (cell j)))
  let b := (v.set 10 (.inl (q+j.val))).set 8 (.inl (rank j))
  have count : b.regs 13 = .inl c := (keep 13 (by decide)).trans ((a.keep 13 (by decide)).trans num)
  have test := wordLt_eval (len := 8) (by omega : c < 2^w) (by omega : rank j < 2^w) count rfl
  by_cases lt : c < rank j
  · refine ⟨_,run.seq (read.seq (.branch_pos (n := 1) (test.trans (by simp [lt]))
      (exec_copy count (by omega)))),?_,idx,?_,eq⟩
    · change Sum.inl c = (Sum.inl (min c (rank j)) : ℕ ⊕ ℝ)
      rw [min_eq_left lt.le]
    intro l hl
    obtain ⟨_,a,_,z,_⟩ := protected_ne hl
    simpa [b,Data.set,a,z] using keep l hl
  refine ⟨_,run.seq (read.seq (.branch_neg (n := 0) (test.trans (by simp [lt])) .skip)),?_,idx,?_,eq⟩
  · change Sum.inl (rank j) = (Sum.inl (min c (rank j)) : ℕ ⊕ ℝ)
    rw [min_eq_right (le_of_not_gt lt)]
  intro l hl
  obtain ⟨_,a,_,z,_⟩ := protected_ne hl
  simpa [Data.set,a,z] using keep l hl

def groupRanks : Block :=
  .seq (zeroScatter tick) <| .seq (.op (.const 11 (.rational 0))) <|
  .seq (.op (.alu .toField 12 ![15])) <| .seq Rank.program <|
  .seq (.op (.copy 7 4)) <| .seq (.op (.copy 4 6)) (update lookup)

variable {α : Type} [Fintype α] (e : α ≃ Fin (k*n)) (P : α → Prop) [DecidablePred P]

theorem groupRanks_spec
    (test : ∀ i, P (e.symm i) ↔ 0 < counts labels i ∧ counts labels i < (n:ℝ))
    (h : Bounds s (k*n)) (src : s.regs 5 = .inl p)
    (dst : s.regs 4 = .inl q) (cur : s.regs 13 = .inl q) (len : s.regs 14 = .inl (k*n))
    (cols : s.regs 15 = .inl n) (out : s.regs 6 = .inl r) (data : Indices s p labels)
    (wide : n < 2^w) (safe : p+k*n ≤ q) (room : q+k*n < 2^w) (fit : k*n+1 < 2^w)
    (gap : r+k*n ≤ q) (next : p+k*n ≤ r ∨ r ≤ p) :
    ∃ t, ExecWithin w groupRanks s t (42*(k*n)+18) ∧
      t.regs 13 = .inl (Fintype.card (Subtype P)) ∧
      (∀ i : Fin (k*n), t.mem (r+i.val) =
        .inl (min (Fintype.card (Subtype P)) (Rank.entry e P (key labels i)))) ∧
      ∀ j, (j < r ∨ r+k*n ≤ j) → (j < q ∨ q+k*n ≤ j) → t.mem j = s.mem j := by
  obtain ⟨d,run,_,a,_,fr⟩ := histogram labels h src dst cur len cols data wide safe room
  have low := exec_zero (s := d) (dst := 11) (w := w)
  have high := exec_toField (s := d.set 11 (.inr 0)) (a := 15) (dst := 12)
    ((fr.reg 15 (by decide)).trans cols) wide
  let b := (d.set 11 (.inr 0)).set 12 (.inr (n:ℝ))
  obtain ⟨u,go,num,tab,g⟩ := Rank.program_spec (s := b) e P test
    ((fr.reg 1 (by decide)).trans h.one) ((fr.reg 2 (by decide)).trans h.len)
    ((fr.reg 4 (by decide)).trans dst) rfl rfl a room fit
  have addr := (g.reg 4 (by decide)).trans (show b.regs 4 = _ from (fr.reg 4 (by decide)).trans dst)
  have move := exec_copy (dst := 7) addr (by omega : q < 2^w)
  have dest := exec_copy (s := u.set 7 (.inl q)) (dst := 4) (a := 6)
    ((g.reg 6 (by decide)).trans ((fr.reg 6 (by decide)).trans out)) (by omega : r < 2^w)
  let v := (u.set 7 (.inl q)).set 4 (.inl r)
  have keep (j) (hj : j < q ∨ q+k*n ≤ j) : v.mem j = s.mem j :=
    (g.mem j (by simp; omega)).trans (fr.mem j (by simp; omega))
  have size : Fintype.card (Subtype P) ≤ k*n :=
    (Fintype.card_subtype_le _).trans_eq ((Fintype.card_congr e).trans (Fintype.card_fin _))
  have small (i : Fin (k*n)) : Rank.entry e P i ≤ k*n := by
    unfold Rank.entry
    split
    · exact (Sequence.rankBefore.mono e P i.isLt.le).trans
        ((Sequence.rankBefore.finish e P).le.trans size)
    exact le_rfl
  obtain ⟨t,last,_,ans,regs,rest⟩ := gather labels (s := v)
    ⟨(g.reg 1 (by decide)).trans ((fr.reg 1 (by decide)).trans h.one),
      (g.reg 2 (by decide)).trans ((fr.reg 2 (by decide)).trans h.len)⟩
    ((g.reg 5 (by decide)).trans ((fr.reg 5 (by decide)).trans src)) rfl rfl
    ((g.reg 15 (by decide)).trans ((fr.reg 15 (by decide)).trans cols)) num
    (fun i => (keep _ (by omega)).trans (data i)) _ small tab wide size safe room gap next
  refine ⟨t,?_,(regs 13 (by decide)).trans num,ans,fun j a b => (rest j a).trans (keep j b)⟩
  exact (run.within.seq (low.within.seq (high.within.seq (go.seq (move.within.seq
    (dest.within.seq last.within)))))).mono (by omega)

end MatrixAlgorithms.Indexed.RowHistogram

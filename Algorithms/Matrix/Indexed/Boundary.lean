import Algorithms.Matrix.Sparse.Theory.Layered
import Algorithms.Machine.Algebraic.PairCredit
import Algorithms.Machine.Memory.Scratch
import Algorithms.Machine.Record.Fold
import Algorithms.Matrix.Core.Memory

/-! For each weighted edge read its two owners. Equal owners contribute nothing. The sentinel for missing owners has a separate scratch cell beyond the returned range. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n p q r w : ℕ} {s t : D} {owner : Fin m → Option (Fin n)} {d : Option (Fin n) → ℝ}

structure Edge (m : ℕ) where
  src : Fin m
  dst : Fin m
  weight : ℝ

def Edge.cells (e : Edge m) : Cells := [.inl e.src.val,.inl e.dst.val,.inr e.weight]

def key : Option (Fin n) → ℕ
  | none => n
  | some i => i.val

theorem key_le (i : Option (Fin n)) : key i ≤ n := by
  cases i with
  | none => exact le_rfl
  | some i => exact i.isLt.le

theorem key_inj : Function.Injective (key (n := n)) := by
  rintro (_|x) (_|y) eq
  · rfl
  · exact (y.isLt.ne eq.symm).elim
  · exact (x.isLt.ne eq).elim
  exact congrArg some (Fin.ext eq)

def Keys (s : D) (q : ℕ) (owner : Fin m → Option (Fin n)) :=
  Column s (fun j : Fin m => q+j.val) (Sum.inl ∘ key) owner

def Totals (s : D) (p : ℕ) (d : Option (Fin n) → ℝ) :=
  Column s (fun j => p+key j) Sum.inr d

def Edge.add (e : Edge m) (owner : Fin m → Option (Fin n)) (d : Option (Fin n) → ℝ) :=
  Column.pairValue d (owner e.src) (owner e.dst) e.weight

def step : Block :=
  .seq (.seq (loadAt 8 11 6 8) (loadAt 9 11 6 9)) (Column.pairCredit 5 8 9 10 11 13)

abbrev work : Set Reg := {8,9,10,11,13}

theorem step_spec (e : Edge m) (fit : q+m < 2^w) (room : p+n < 2^w)
    (a : s.regs 5 = .inl p) (b : s.regs 6 = .inl q)
    (vals : ([8,9,10] : List Reg).map s.regs = e.cells) (k : Keys s q owner) (x : Totals s p d) :
    ∃ t, Exec w step s t 14 ∧ Totals t p (e.add owner d) ∧
      Frame (M := real) work (Set.Icc p (p+n)) s t := by
  simp only [List.map_cons,List.map_nil,Edge.cells,List.cons.injEq] at vals
  obtain ⟨src,dst,wt,_⟩ := vals
  have l := key_le (owner e.src)
  have h := key_le (owner e.dst)
  have read := exec_loadWordAt (dst := 8) (tmp := 11) b src
    (by omega : q+e.src.val < 2^w) (by omega : key (owner e.src) < 2^w) (k e.src)
  let u := (s.set 11 (.inl (q+e.src.val))).set 8 (.inl (key (owner e.src)))
  have second := exec_loadWordAt (s := u) (base := 6) (index := 9) (dst := 9) (tmp := 11)
    b dst (by omega : q+e.dst.val < 2^w) (by omega : key (owner e.dst) < 2^w) (k e.dst)
  let v := (u.set 11 (.inl (q+e.dst.val))).set 9 (.inl (key (owner e.dst)))
  have col : Totals v p d := x
  obtain ⟨t,run,out,fr⟩ := Column.pairCredit_spec (base := 5) (left := 8) (right := 9)
    (amount := 10) (tmp := 11) (addr := 13) (x := owner e.src) (y := owner e.dst)
    col key_inj a rfl rfl wt (by omega : p+key (owner e.src) < 2^w) (by omega) (by decide)
  have reads : Exec w (.seq (loadAt 8 11 6 8) (loadAt 9 11 6 9)) s v 4 := read.seq second
  have before := Frame.scratch reads.within work (by decide)
  refine ⟨_,(read.seq second).seq run,out,(before.union fr).mono ?_ ?_⟩
  · intro i hi
    simp [work] at hi ⊢
    tauto
  intro j hj
  simp at hj ⊢
  omega
end MatrixAlgorithms.Indexed.Boundary

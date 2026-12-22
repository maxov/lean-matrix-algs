import Algorithms.Machine.Memory.Scratch
import Algorithms.Laplacian.Factor.Storage.Rows.Buffer

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {N B p q r c w i : ℕ} {s d : D} {H L : Bag N} {k : Fin N}
    {dead : Finset (Fin N)} {e : Edge N}

structure Reader (N B p q r c : ℕ) (k : Fin N) (s : D) : Prop extends Pointers N B p s where
  zero : s.regs 0 = .inl 0
  lab : s.regs 16 = .inl r
  weight : s.regs 15 = .inl c
  mark : s.regs 17 = .inl q
  pivot : s.regs 18 = .inl k.val

def fetch : Block :=
  .seq (.op (.alu .wordMul 8 ![23,3])) <|
  .seq (.op (.alu .wordAdd 8 ![18,8])) <|
  .seq (loadAt 9 11 21 8) (loadAt 11 11 17 9)

def visit : Block := .seq fetch (.branch (belowLength 0 11) .skip accept)

theorem visit_spec (h : Reader N B p q r c k s) (flags : Marked dead q s)
    (cur : s.regs 3 = .inl i) (lt : i < B)
    (cell : s.mem (ids p N+addr k i) = .inl (other k e).val)
    (wt : s.mem (values p N B+addr k i) = .inr e.w) (buf : Buffer k r c L s)
    (sep : stop p N B ≤ r) (low : q+N ≤ r) (fit : r < 2^w)
    (space : eligible dead k e → r+L.length < c ∧ c+L.length < 2^w) :
    ∃ t, ExecWithin w visit s t 16 ∧ Buffer k r c (L++[e].filter (eligible dead k)) t ∧
      (∀ j, Safe j → t.regs j = s.regs j) ∧
      (∀ a, a < r ∨ c+(L++[e].filter (eligible dead k)).length ≤ a → t.mem a = s.mem a) := by
  let j := other k e
  let flag := if j ∈ dead then 1 else 0
  have idx := below k lt
  have pos : addr k i = k.val + N*i := rfl
  have lb : B ≤ N*B := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt k.isLt)
  have bound : flag ≤ 1 := by unfold flag; split <;> decide
  have wide : N < 2^w := by omega
  have valid : ids p N+addr k i < stop p N B := by unfold stop values; omega
  have get : ∃ d, Exec w fetch s d 6 ∧ d.regs 8 = .inl (addr k i) ∧
      d.regs 9 = .inl j.val ∧ d.regs 11 = .inl flag := by
    have endAddr : stop p N B = ids p N+N*B+N*B := rfl
    refine ⟨_,thenDo 5 (exec_wordMul h.dim cur (by omega) (by omega) (by omega)) <|
      thenDo 4 (exec_wordAdd (u := k.val) (v := N*i) (by exact h.pivot) rfl (by omega)) <|
      thenDo 2 (exec_loadWordAt (a := ids p N) (i := addr k i)
        (by exact h.labels) rfl (by omega) (j.isLt.trans wide) cell)
      (exec_loadWordAt (a := q) (i := j.val) (j := flag) (by exact h.mark) rfl (by omega)
        (by have := k.isLt; omega) (flags j)),rfl,rfl,rfl⟩
  obtain ⟨d,run,offset,label,status⟩ := get
  have f := Frame.scratch run.within {j | 8 ≤ j.val ∧ j.val ≤ 11} (by decide)
  have keep (j : Reg) (hj : Safe j) := f.reg j
    ((show ∀ j : Reg, Safe j → j ∉ {j : Reg | 8 ≤ j.val ∧ j.val ≤ 11} by decide) j hj)
  have hd : Pointers N B p d :=
    ⟨(keep 1 (by decide)).trans h.one,(keep 20 (by decide)).trans h.lengths,
     (keep 21 (by decide)).trans h.labels,(keep 22 (by decide)).trans h.weights,
     (keep 23 (by decide)).trans h.dim⟩
  have db : Buffer k r c L d := by
    refine ⟨(f.reg 2 (by decide)).trans buf.len,(f.reg 7 (by decide)).trans buf.total,?_⟩
    rw [f.mem_eq]
    exact buf.cells
  have cmp := wordLt_eval (Nat.two_pow_pos w) (by have := k.isLt; omega : flag < 2^w)
    ((keep 0 (by decide)).trans h.zero) status
  by_cases stale : j ∈ dead
  · have yes : 0 < flag := by simp [flag,stale]
    have skip : eligible dead k e = false := by simpa [eligible,j] using stale
    simp only [List.filter_cons,skip,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
    exact ⟨d,⟨6+1,by decide,run.seq (.branch_pos (cmp.trans (by simp [yes])) .skip)⟩,
      db,keep,fun _ _ => congrFun f.mem_eq _⟩
  have no : ¬0 < flag := by simp [flag,stale]
  have live : eligible dead k e = true := by simpa [eligible,j] using stale
  obtain ⟨size,room⟩ := space live
  obtain ⟨t,add,out,kt,mt⟩ := accept_spec hd db ((keep 16 (by decide)).trans h.lab)
    ((keep 15 (by decide)).trans h.weight) offset (e := e) label
    ((congrFun f.mem_eq _).trans wt) lt sep size room
  simp only [List.filter_cons,live,ite_true,List.filter_nil]
  refine ⟨_,(run.seq (.branch_neg (cmp.trans (by simp [no])) add)).within,out,
    fun a ha => (kt a ha).trans (keep a ha),?_⟩
  intro a ha
  rw [List.length_append,List.length_singleton] at ha
  exact (mt _ (by omega) (by omega)).trans (congrFun f.mem_eq _)

end
end GraphAlgorithms.Elim.Incidence.Machine

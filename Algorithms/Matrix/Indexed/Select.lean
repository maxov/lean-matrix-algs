import Algorithms.Matrix.Vector.Update
import Algorithms.Machine.Algebraic.Equality
import Algorithms.Machine.Record.Select
import Algorithms.Machine.Memory.Scratch

/-! Filter a column of words or field values by a real mask. With no
source column the same scan returns original indices. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Select
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p q : ℕ} {s t : D} {x : Vec n} {y : Fin n → ℕ ⊕ ℝ} {src : Option Reg}

def keep (x : Vec n) (i : Fin n) := decide (x i ≠ 0)

def selected (x : Vec n) := (List.finRange n).filter (keep x)

theorem length_le (x : Vec n) : (selected x).length ≤ n := by
  simpa [selected] using List.length_filter_le (keep x) (List.finRange n)

def fetch : Option Reg → Block
  | none => .op (.copy 8 3)
  | some r => loadAt 8 10 r 3

def step (src : Option Reg) : Block :=
  .seq (fetch src) <| .seq (loadAt 9 10 6 3) (.op (.alu .wordAdd 3 ![3,1]))

def run (src : Option Reg) : Block :=
  Record.select 3 2 4 1 [8] (step src) (.test .eq ![9,11])

abbrev Fixed (r : Reg) := Protected r ∧ r ≠ 4

def Column (s : D) (p : ℕ) (y : Fin n → ℕ ⊕ ℝ) : Option Reg → Prop
  | none => ∀ i, y i = .inl i.val
  | some r => Fixed r ∧ ∃ a, s.regs r = .inl a ∧ a+n ≤ p ∧ ∀ i, s.mem (a+i.val) = y i

structure Reading (s : D) (p i : ℕ) (d : D) : Prop where
  index : d.regs 3 = .inl i
  same : ∀ r, Fixed r → d.regs r = s.regs r
  zero : d.regs 11 = .inr 0
  data : ∀ a, a < p → d.mem a = s.mem a

private theorem fetch_spec {d : D} {i : Fin n} (h : Reading s p i.val d)
    (a : Column s p y src) (fits : admissible w (y i)) (room : p < 2^w) :
    ∃ u, ExecWithin w (fetch src) d u 2 ∧ u.regs 8 = y i ∧
      Frame {8,10} ∅ d u := by
  cases src with
  | none =>
    rw [a i] at fits ⊢
    have ex := (exec_copy (dst := 8) h.index (of_decide_eq_true fits)).within
    exact ⟨_,ex.mono (by decide),rfl,Frame.scratch ex _ (by decide)⟩
  | some r =>
    obtain ⟨free,b,base,le,cell⟩ := a
    have eq := (h.data (b+i.val) (by omega)).trans (cell i)
    have ex := (exec_loadAt (tmp := 10) (dst := 8) (w := w) ((h.same r free).trans base)
      h.index (by omega) (by rw [eq]; exact fits)).within
    exact ⟨_,ex,eq,Frame.scratch ex _ (by simp [loadAt,Frame.destination])⟩


private theorem step_spec {d : D} (i : Fin n) (h : Reading s p i.val d)
    (a : Column s p y src) (fits : admissible w (y i)) (room : p < 2^w)
    (base : s.regs 6 = .inl q) (before : q+n ≤ p) (data : Holds s q x)
    (one : s.regs 1 = .inl 1) :
    ∃ u, ExecWithin w (step src) d u 5 ∧ Reading s p (i.val+1) u ∧
      u.regs 4 = d.regs 4 ∧ u.mem = d.mem ∧
      (Cond.test (M := real) .eq ![9,11]).eval w u = some (!keep x i) ∧
      (keep x i → [8].map u.regs = [y i]) := by
  obtain ⟨u,read,val,fr⟩ := fetch_spec h a fits room
  have idx := (fr.reg 3 (by decide)).trans h.index
  have atMask := (fr.reg 6 (by decide)).trans ((h.same 6 (by decide)).trans base)
  have load := exec_loadFieldAt (w := w) (dst := 9) (tmp := 10) atMask idx (by omega)
    ((congrFun fr.mem_eq _).trans ((h.data (q+i.val) (by omega)).trans (data i)))
  let v := (u.set 10 (.inl (q+i.val))).set 9 (.inr (x i))
  have inc := exec_wordAdd (x := v) (w := w) (dst := 3) (a := 3) (b := 1) (u := i.val) (v := 1)
    idx ((fr.reg 1 (by decide)).trans ((h.same 1 (by decide)).trans one)) (by omega)
  let t := v.set 3 (.inl (i.val+1))
  have zero : t.regs 11 = .inr 0 := (fr.reg 11 (by decide)).trans h.zero
  refine ⟨t,read.seq (load.seq inc).within,⟨rfl,?_,zero,fun j hj =>
    (congrFun fr.mem_eq j).trans (h.data j hj)⟩,fr.reg 4 (by decide),fr.mem_eq,
    (eq_eval (s := t) (a := 9) (x := x i) w rfl zero).trans ?_,fun _ => congrArg List.singleton val⟩
  · intro r hr
    have ne := (by decide : ∀ r : Reg, Fixed r → r ≠ 3 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10) r hr
    simp only [t,v,Data.set,Function.update_of_ne ne.1,Function.update_of_ne ne.2.2.1,
      Function.update_of_ne ne.2.2.2]
    exact (fr.reg r (by simp [ne.2.1,ne.2.2.2])).trans (h.same r hr)
  simp [keep]

theorem run_spec (h : Bounds s n) (z : s.regs 11 = .inr 0)
    (idx : s.regs 3 = .inl 0) (dest : s.regs 4 = .inl p)
    (a : Column s p y src) (valid : ∀ i, admissible w (y i))
    (base : s.regs 6 = .inl q) (before : q+n ≤ p) (data : Holds s q x)
    (room : p+(selected x).length < 2^w) :
    ∃ t, ExecWithin w (run src) s t (n*11+2) ∧
      t.regs 4 = .inl (p+(selected x).length) ∧ OutputsSlice t.mem p ((selected x).map y) ∧
      (∀ r, Fixed r → t.regs r = s.regs r) ∧ Outside s t p (selected x).length := by
  have stable (i) (d e : D) (u : Reading s p i d)
      (reg : ∀ j, j ≠ 4 → e.regs j = d.regs j)
      (mem : ∀ j, j < p ∨ p+(selected x).length*1 ≤ j → e.mem j = d.mem j) :
      Reading s p i e :=
    ⟨(reg 3 (by decide)).trans u.index,fun j hj => (reg j hj.2).trans (u.same j hj),
      (reg 11 (by decide)).trans u.zero,fun j hj => (mem j (.inl hj)).trans (u.data j hj)⟩
  obtain ⟨t,exec,inv,cur,out,fr⟩ := Record.select_spec (body := step src) (idx := 3)
    (len := 2) (ptr := 4) (one := 1) (is := [8]) (drop := .test .eq ![9,11])
    (keep x) (fun i => [y i]) (fun _ => rfl)
    (fun i _ v hv => (List.mem_singleton.mp hv).symm ▸ valid i)
    (by decide) (by decide) (by omega) (by simpa [selected] using room) (Reading s p)
    (fun _ _ u => ⟨u.index,(u.same 2 (by decide)).trans h.len,(u.same 1 (by decide)).trans h.one⟩)
    ⟨idx,fun _ _ => rfl,z,fun _ _ => rfl⟩ dest stable
    (fun i _ u => step_spec i u a (valid i) (by omega) base before data h.one)
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one,← List.map_eq_flatMap] at cur out fr
  exact ⟨t,exec,cur,out,inv.same,fr⟩

end MatrixAlgorithms.Indexed.Select

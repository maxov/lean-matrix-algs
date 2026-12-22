import Algorithms.Machine.Record.Build
import Algorithms.Machine.Algebraic.Arithmetic
import Algorithms.Matrix.Workspace.Output

/-! Initialize fixed-width records with indices, strided pointers and constants. The target page can contain arbitrary old data. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

namespace Template

inductive Field where
  | zero | one | index | pointer | value

def reg : Field → Reg
  | .zero => 5
  | .one => 1
  | .index => 8
  | .pointer => 9
  | .value => 6

def cell (b step index : ℕ) (v : Cell) : Field → Cell
  | .zero => .inl 0
  | .one => .inl 1
  | .index => .inl index
  | .pointer => .inl (b+index*step)
  | .value => v

def rows (n b step : ℕ) (v : Cell) (fs : List Field) :=
  (List.finRange n).flatMap fun i => fs.map (cell b step i.val v)

def advance : Block :=
  .seq (.op (.copy 8 3)) <| .seq (.op (.alu .wordMul 9 ![3,10])) <|
    .seq (.op (.alu .wordAdd 9 ![7,9])) (.op (.alu .wordAdd 3 ![3,1]))

def build (p q r : Slot) (i : Page) (step : ℕ) (fs : List Field) : Program :=
  invokeWith [(1,33),(2,p),(3,32),(4,slot i),(5,32),(6,r),(7,q)]
    (.seq (.op (.const 10 (.word step))) (Record.tabulate 3 2 4 1 (fs.map reg) advance))

variable {step : ℕ} {v : Cell} {fs : List Field}

theorem build_spec (h : Ready w a s) (count : get s p = .inl n) (src : get s q = .inl b)
    (val : get s r = v) (num : n < a) (size : n*fs.length < a)
    (small : step < 2^w) (fit : b+n*step < 2^w) :
    ∃ t, ExecWithin w (build p q r i step fs) s t (7+(1+(n*(4+2*fs.length+2)+2))) ∧
      Packed a t i (rows n b step v fs) ∧ Changed a s t i := by
  have := h.room i
  have bound (k : Fin n) := Nat.mul_le_mul_right step k.isLt.le
  have value : admissible w v = true := by rw [← val]; exact h.valid r
  let f (k : Fin n) := fs.map (cell b step k.val v)
  have valid (k : Fin n) : Record.Valid w (f k) := by
    intro u hu
    obtain ⟨field,_,rfl⟩ := List.mem_map.mp hu
    have := bound k
    cases field <;> first | exact value | exact decide_eq_true (by omega)
  have len : (rows n b step v fs).length = n*fs.length := by
    rw [rows,Record.cells_length f (n := fs.length) (fun _ => List.length_map _),List.length_finRange]
  suffices ∃ t, ExecWithin w (build p q r i step fs) s t (7+(1+(n*(4+2*fs.length+2)+2))) ∧
      OutputsSlice t.mem (base a i) (rows n b step v fs) ∧ Changed a s t i by
    obtain ⟨t,run,out,fr⟩ := this
    exact ⟨_,run,⟨len.trans_lt size,out⟩,fr⟩
  apply page_spec (fun m => OutputsSlice m (base a i) (rows n b step v fs)) h
    (by simp only [List.map_cons,List.map_nil]; decide)
  intro d _ setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.zero,h.ptr,count,src,val] at setup
  obtain ⟨one,numAt,idx,dest,zero,data,ptr,_⟩ := setup
  let I (k : ℕ) (e : D) := e.regs 3 = .inl k ∧ e.regs 1 = .inl 1 ∧ e.regs 2 = .inl n ∧
    e.regs 5 = .inl 0 ∧ e.regs 6 = v ∧ e.regs 7 = .inl b ∧ e.regs 10 = .inl step
  have init := exec_word (s := d) (dst := 10) small
  have start : I 0 (d.set 10 (.inl step)) := ⟨idx,one,numAt,zero,data,ptr,rfl⟩
  have next (k : Fin n) (e : D) (ok : I k.val e) : ∃ u,
      ExecWithin w advance e u 4 ∧ I (k.val+1) u ∧ u.regs 4 = e.regs 4 ∧
      u.mem = e.mem ∧ (fs.map reg).map u.regs = f k := by
    obtain ⟨cur,inc,cnt,z,y,pointer,stride⟩ := ok
    have := bound k
    have lim : k.val < 2^w := by omega
    have copy := exec_copy (dst := 8) cur lim
    let a₁ := e.set 8 (.inl k.val)
    have mul := exec_wordMul (s := a₁) (dst := 9) (a := 3) (b := 10) (j := step)
      cur stride lim small (by omega)
    let a₂ := a₁.set 9 (.inl (k.val*step))
    have add := exec_wordAdd (x := a₂) (dst := 9) (a := 7) (b := 9)
      (u := b) (v := k.val*step) pointer rfl (by omega : b+k.val*step < 2^w)
    let a₃ := a₂.set 9 (.inl (b+k.val*step))
    have incStep := exec_wordAdd (x := a₃) (dst := 3) (a := 3) (b := 1)
      (u := k.val) (v := 1) cur inc (by omega : k.val+1 < 2^w)
    refine ⟨a₃.set 3 (.inl (k.val+1)),(copy.seq (mul.seq (add.seq incStep))).within,
      ⟨rfl,inc,cnt,z,y,pointer,stride⟩,rfl,rfl,?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro field _
    cases field <;> first | rfl | exact z | exact inc | exact y
  have free : (4 : Reg) ∉ fs.map reg := by
    intro bad
    obtain ⟨field,_,eq⟩ := List.mem_map.mp bad
    cases field <;> revert eq <;> decide
  obtain ⟨e,run,_,out,fr⟩ := Record.tabulate_spec (body := advance)
    (idx := 3) (len := 2) (is := fs.map reg) (one := 1) (ptr := 4) (p := base a i)
    f (by simp [f]) valid (by decide) free (by omega) (by rw [List.length_map]; omega) I
    (by rintro _ _ ⟨c,o,n,_⟩; exact ⟨c,n,o⟩) start dest
    (by
      intro k u l ok keep _
      unfold I
      simp only [keep _ (by decide : (3 : Reg) ≠ 4),keep _ (by decide : (1 : Reg) ≠ 4),
        keep _ (by decide : (2 : Reg) ≠ 4),keep _ (by decide : (5 : Reg) ≠ 4),
        keep _ (by decide : (6 : Reg) ≠ 4),keep _ (by decide : (7 : Reg) ≠ 4),
        keep _ (by decide : (10 : Reg) ≠ 4)]
      exact ok) next
  rw [List.length_map] at run fr
  exact ⟨_,init.within.seq run,out,fun u hu => fr u (by omega)⟩

end Template
end
end MatrixAlgorithms.Workspace

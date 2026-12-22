import Algorithms.Machine.Memory.Scratch
import Algorithms.Laplacian.Factor.Storage.Setup.Copies
import Algorithms.Graph.Incidence.Layout
import Algorithms.Laplacian.Schur.Theory.Ground

/-! Scan m ordinary edges followed by n ground connections from the diagonal.
The program never constructs a separate grounded graph. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m r N B p : ℕ} {s t : D} {H : Bag N} {e : Edge N}
  {G : Graph n m} {d : Vec n}

open GraphAlgorithms.Schur

structure GroundData (G : Graph n m) (d : Vec n) (r B p : ℕ) (s : D) : Prop
    extends Pointers (n+1) B p s where
  len : s.regs 2 = .inl (m+n)
  rows : s.regs 7 = .inl 1
  cols : s.regs 5 = .inl (COO.columns m)
  values : s.regs 6 = .inl (COO.weights m)
  edges : s.regs 14 = .inl m
  shift : s.regs 15 = .inl (COO.width m)
  copies : s.regs 16 = .inl r
  scale : s.regs 17 = .inr (r : ℝ)
  zero : s.regs 18 = .inr 0
  data : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords
  diag : Holds s (COO.width m) d
  space : COO.width m+n ≤ p

abbrev Retain (j : Reg) := j ≠ 3 ∧ j ≠ 4 ∧ (j.val < 8 ∨ 14 ≤ j.val)

theorem GroundData.keep {q z : ℕ} (h : GroundData G d r B p s) (same : ∀ j, Retain j → t.regs j = s.regs j)
    (mem : Outside s t q z) (sep : COO.width m+n ≤ q) : GroundData G d r B p t := by
  obtain ⟨⟨one,len,lab,wt,dim⟩,num,rows,cols,v,m',sh,c,sc,zero,mat,diag,space⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,mat.keep mem ?_ ?_ ?_,
    fun i => (mem _ (by omega)).trans (diag i),space⟩
  all_goals first | rwa [same _ (by decide)]
                  | (unfold COO.width COO.height COO.weights COO.columns at sep;
                     try unfold COO.weights
                     try unfold COO.columns
                     omega)

def ordinary : Block :=
  .seq (loadAt 8 11 7 3) <| .seq (loadAt 9 11 5 3) <| .seq (loadAt 10 11 6 3) <|
  .seq (.op (.alu .wordAdd 8 ![8,1])) (.op (.alu .wordAdd 9 ![9,1]))

def ground : Block :=
  .seq (.op (.alu .wordSub 8 ![3,14])) <| .seq (loadAt 10 11 15 8) <|
  .seq (.op (.alu .wordAdd 8 ![8,1])) (.op (.const 9 (.word 0)))

def stage : Block :=
  .seq (.branch (belowLength 3 14) ordinary ground) (.op (.alu .div 10 ![10,17]))

theorem stage_spec (h : GroundData G d r B p s) (hd : ∀ i, 0 ≤ d i) (hr : 0 < r)
    (i : Fin (m+n)) (cur : s.regs 3 = .inl i.val) (fit : stop p (n+1) B < 2^w) :
    let A := grounded G d hd
    ∃ t, ExecWithin w stage s t 10 ∧ t.regs 8 = .inl (A.src i).val ∧
      t.regs 9 = .inl (A.dst i).val ∧ t.regs 10 = .inr (A.weight i / r) := by
  have room := h.space
  have hi : p+(n+1) ≤ stop p (n+1) B := by unfold stop values ids; omega
  have size : m+n < 2^w := by unfold COO.width COO.height COO.weights COO.columns at room; omega
  have test := wordLt_eval (i.isLt.trans size) (by omega : m < 2^w) cur h.edges
  cases i using Fin.addCases with
  | left i =>
    have bounds : 1+m ≤ p ∧ COO.columns m+m ≤ p ∧ COO.weights m+m ≤ p := by
      unfold COO.width COO.height COO.weights COO.columns at room
      unfold COO.weights COO.columns; omega
    have get : ∃ t, Exec w ordinary s t 8 ∧ t.regs 8 = .inl (G.src i).succ.val ∧
        t.regs 9 = .inl (G.dst i).succ.val ∧ t.regs 10 = .inr (G.weight i) := by
      refine ⟨_,thenDo 6 (exec_loadWordAt (i := i.val) h.rows cur (by omega)
        ((G.src i).isLt.trans (by omega)) (h.data.row i)) <|
        thenDo 4 (exec_loadWordAt (a := COO.columns m) (i := i.val) (by exact h.cols)
          (by exact cur) (by omega) ((G.dst i).isLt.trans (by omega)) (h.data.col i)) <|
        thenDo 2 (exec_loadFieldAt (a := COO.weights m) (i := i.val)
          (by exact h.values) (by exact cur) (by omega) (h.data.weight i)) <|
        thenDo 1 (exec_wordAdd (u := (G.src i).val) (v := 1) rfl (by exact h.one) (by omega))
          (exec_wordAdd (u := (G.dst i).val) (v := 1) rfl (by exact h.one) (by omega)),
        rfl,rfl,rfl⟩
    obtain ⟨t,run,x,y,z⟩ := get
    have f := Frame.scratch run.within {j | 8 ≤ j.val ∧ j.val ≤ 11} (by decide)
    have div := exec_div (dst := 10) (w := w) z ((f.reg 17 (by decide)).trans h.scale) (by positivity)
    simp only [grounded,Fin.append_left]
    exact ⟨_,((Cslib.Program.Exec.branch_pos (test.trans (by simp)) run).seq div).within,x,y,rfl⟩
  | right i =>
    have get : ∃ t, Exec w ground s t 5 ∧ t.regs 8 = .inl i.succ.val ∧
        t.regs 9 = .inl 0 ∧ t.regs 10 = .inr (d i) := by
      have sub := exec_wordSub (dst := 8) cur h.edges
        ((Fin.natAdd m i).isLt.trans size) (by simp)
      rw [Fin.val_natAdd,Nat.add_sub_cancel_left] at sub
      exact ⟨_,thenDo 4 sub <|
        thenDo 2 (exec_loadFieldAt (a := COO.width m) (i := i.val)
          (by exact h.shift) rfl (by omega) (h.diag i)) <|
        thenDo 1 (exec_wordAdd (u := i.val) (v := 1) rfl (by exact h.one) (by omega))
          (exec_word (Nat.two_pow_pos w)),rfl,rfl,rfl⟩
    obtain ⟨t,run,x,y,z⟩ := get
    have f := Frame.scratch run.within {j | 8 ≤ j.val ∧ j.val ≤ 11} (by decide)
    have div := exec_div (dst := 10) (w := w) z ((f.reg 17 (by decide)).trans h.scale) (by positivity)
    simp only [grounded,Fin.append_right]
    exact ⟨_,⟨5+2+1,by decide,(Cslib.Program.Exec.branch_neg (test.trans (by simp)) run).seq div⟩,
      x,y,rfl⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

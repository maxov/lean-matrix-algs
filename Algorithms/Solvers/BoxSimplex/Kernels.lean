import Algorithms.Solvers.BoxSimplex.Factor
import Algorithms.Matrix.Workspace.Pointwise
import Algorithms.Matrix.Vector.Scalar

/-! Workspace kernels for both players. The box update has equal cost
on the two faces and in the interior. Reweighting can reuse the input
page, and its scale word and all other saved arguments survive. -/
noncomputable section
namespace RAMLib.BoxSimplex.Kernels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic RAMLib.Registers
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Kernel

private def minusFace : Block :=
  .branch (.test .lt ![8,10])
    (.seq (.op (.alu .neg 8 ![8])) (.op (.alu .div 8 ![8,10])))
    (.op (.const 8 (.rational (-1))))

private def plusFace : Block :=
  .branch (.test .lt ![8,10])
    (.seq (.op (.alu .neg 8 ![8])) minusFace)
    (.seq (.op (.const 8 (.rational 1))) <|
      .seq (.op (.copy 8 8)) (.op (.copy 8 8)))

private def clamp : Block :=
  .seq (.op (.alu .add 10 ![9,9])) <| .seq (.op (.alu .neg 8 ![8])) plusFace

private theorem minus_spec {w : ℕ} {d : D} {x y : ℝ}
    (hx : d.regs 8 = .inr x) (hy : d.regs 10 = .inr (2*y)) (lo : -x < 2*y) :
    ∃ t, Exec w minusFace d t 3 ∧ t.regs 8 = .inr (minimize x y) := by
  rw [minimize,ite_eq_right (not_le.mpr lo)]
  have h := lt_eval w hx hy
  split
  next hi =>
    refine ⟨_,.branch_neg (n := 1) (h.trans (by simp [hi])) (exec_rational w (-1)),?_⟩
    norm_num [Data.set]
  next hi =>
    have p : 2*y ≠ 0 := by linarith
    exact ⟨_,.branch_pos (n := 2) (h.trans (by simp [lt_of_not_ge hi]))
      ((exec_neg (dst := 8) hx).seq (exec_div (a := 8) (b := 10) (dst := 8) (x := -x) (y := 2*y) rfl hy p)),rfl⟩

private theorem plus_spec {w : ℕ} {d : D} {x y : ℝ}
    (hx : d.regs 8 = .inr (-x)) (hy : d.regs 10 = .inr (2*y)) :
    ∃ t, Exec w plusFace d t 5 ∧ t.regs 8 = .inr (minimize x y) := by
  have h := lt_eval w hx hy
  by_cases lo : -x < 2*y
  · obtain ⟨t,run,out⟩ := minus_spec (d := d.set 8 (.inr (- -x))) (w := w)
      (x := x) (by simp [Data.set]) hy lo
    exact ⟨_,.branch_pos (n := 4) (h.trans (by simp [lo])) ((exec_neg hx).seq run),out⟩
  rw [minimize,ite_eq_left (le_of_not_gt lo)]
  exact ⟨_,.branch_neg (n := 3) (h.trans (by simp [lo]))
    (exec_one.seq ((exec_realCopy (u := 1) rfl).seq (exec_realCopy (u := 1) rfl))),rfl⟩

def response : Scalar minimize where
  code := clamp
  cost := 7
  correct := by
    refine ⟨rfl,?_⟩
    intro w d x y hx hy
    let e := (d.set 10 (.inr (y+y))).set 8 (.inr (-x))
    obtain ⟨t,run,out⟩ := plus_spec (d := e) (w := w) (x := x) (y := y)
      rfl (by rw [two_mul]; rfl)
    have ex : Exec w clamp d t 7 :=
      thenDo 6 (exec_add (dst := 10) hy hy) (thenDo 5 (exec_neg (dst := 8) (a := 8) (x := x) hx) run)
    exact ⟨_,ex,out,Frame.scratch ex.within _ (by decide)⟩

def scale (p q : Slot) (i : Page) : Workspace.Program :=
  invokeWith [(1,p),(11,q),(12,33),(13,slot i)]
    (Registers.rename (Registers.initial (by decide : 15 ≤ 24)) Factor.unary.map)

theorem scale_spec {w a m n : ℕ} {s : Machine} {p q : Slot} {i : Page} {x : Vec n}
    (h : Ready w a s) (precision : get s p = .inl m) (len : get s q = .inl n)
    (v : Stored a s i x) :
    ∃ t, ExecWithin w (scale p q i) s t (n*(8*m+17)+7) ∧
      Stored a t i (fun j => factor m (x j)) ∧ Changed a s t i := by
  rw [show n*(8*m+17)+7 = 4+(n*(8*m+17)+3) by omega]
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) v.size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,precision,len] at setup
  obtain ⟨lim,size,one,ptr,_⟩ := setup
  have fit : m < 2^w := by
    have k : real.validMove w (get s p) = true := h.valid p
    rw [precision] at k
    exact of_decide_eq_true k
  have := h.room i
  have := h.fit
  have := v.size
  obtain ⟨e,go,_,out,_,rest⟩ := Factor.map_spec
    (s := view (Registers.initial (by decide : 15 ≤ 24)) d)
    lim size one ptr (by omega : 1 < 2^w) fit (by omega) (by omega) x
    (fun j => (congrFun mem _).trans (v.data j))
  obtain ⟨t,run,eq,_⟩ := Registers.invoke (x := d) (by decide : 15 ≤ 24) go
  have same := congrArg Data.mem eq
  exact ⟨_,run.within,fun j => (congrFun same _).trans (out j),
    fun z hz => (congrFun same _).trans (rest z hz)⟩

end RAMLib.BoxSimplex.Kernels

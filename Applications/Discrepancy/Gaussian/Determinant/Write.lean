import Applications.Discrepancy.Gaussian.Determinant.Entry

/-! Write the real and imaginary cells of a reduced entry and
advance the cursor. Neither store may touch a source cell. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def write : Prog :=
  .seq (storeAt 8 15 6 3) <| .seq (storeAt 9 15 7 3) (.op (.alu .wordAdd 3 ![3,1]))

theorem write_spec (g : Args s p q r u (n+1)) (sp : Space w lo hi p q r u (n+1))
    (idx : s.regs 3 = .inl i) (lt : i < n*n) (out : Pair s 8 9 x) :
    ∃ t, Exec w write s t 5 ∧ t.regs 3 = .inl (i+1) ∧
      t.mem (r+i) = .inr x.1 ∧ t.mem (u+i) = .inr x.2 ∧
      Frame (M := Q) {3,15} {r+i,u+i} s t := by
  have ord := sp.swap.ordered
  have endFit := sp.swap.high.trans_lt sp.fit
  have put := exec_storeFieldAt (w := w) (tmp := 15) g.dstRe idx (by omega) (by decide) out.1
  let a := (s.set 15 (.inl (r+i))).write (r+i) (.inr x.1)
  have next := exec_storeFieldAt (w := w) (s := a) (tmp := 15) (base := 7) (index := 3)
    (src := 9) (a := u) (i := i) (x := x.2) (by exact g.dstIm) (by exact idx)
    (by omega) (by decide) (by exact out.2)
  let b := (a.set 15 (.inl (u+i))).write (u+i) (.inr x.2)
  let t := b.set 3 (.inl (i+1))
  have inc : Exec (M := Q) w (.op (.alu .wordAdd 3 ![3,1])) b t 1 :=
    exec_wordAdd (u := i) (v := 1) (by exact idx) (by exact g.one) (by omega)
  refine ⟨_,put.seq (next.seq inc),rfl,?_,?_,⟨?_,?_⟩⟩
  · exact (Function.update_of_ne (by omega : r+i ≠ u+i) _ _).trans (Function.update_self ..)
  · simp [t,b,Data.set,Data.write]
  · intro j hj
    simp at hj
    simp [t,b,a,Data.set,Data.write,hj.1,hj.2]
  · intro j hj
    simp at hj
    exact (Function.update_of_ne hj.2 _ _).trans (Function.update_of_ne hj.1 _ _)

def emit : Prog := .seq entry write

theorem emit_spec (z : Fin (n*n)) (sp : Space w lo hi p q r u (n+1))
    (h : Stage s p q r u B c) (mat : Stored s w p q B) (idx : s.regs 3 = .inl z.val) :
    ∃ t, ExecWithin w emit s t 46 ∧ t.regs 3 = .inl (z.val+1) ∧
      t.mem (r+z.val) = .inr (flat (next B c) z).1 ∧
      t.mem (u+z.val) = .inr (flat (next B c) z).2 ∧
      Frame (M := Q) {l : Fin 48 | l = 3 ∨ l ∈ scratch} {r+z.val,u+z.val} s t := by
  obtain ⟨a,run,val,f⟩ := entry_spec z sp h mat idx
  obtain ⟨t,put,inc,x,y,g⟩ := write_spec (h.keep f).args sp
    ((f.reg 3 (by decide)).trans idx) z.isLt val
  refine ⟨_,run.seq put.within,inc,x,y,(f.union g).mono ?_ (by simp)⟩
  intro j hj
  simp [scratch] at hj ⊢
  omega

end
end MatrixDiscrepancy.Gaussian.Exact.RAM

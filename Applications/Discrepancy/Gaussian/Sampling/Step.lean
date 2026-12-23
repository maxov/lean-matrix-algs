import Applications.Discrepancy.Gaussian.Sampling.Sample

/-! Commit the two sample components, preserving the header,
the original input and all other sample cells. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def put : Prog :=
  .seq (storeAt 26 15 38 44) <| .seq (storeAt 27 15 39 44) (.op (.alu .wordAdd 44 ![44,35]))

theorem put_spec {y : G} (g : Header s n) (fit : endPtr n < 2^w)
    (idx : s.regs 44 = .inl c.val) (out : Pair s 26 27 y) :
    ∃ t, Exec w put s t 5 ∧ Header t n ∧ t.regs 44 = .inl (c.val+1) ∧
      t.mem (realBase n+c.val) = .inr y.1 ∧ t.mem (imagBase n+c.val) = .inr y.2 ∧
      ∀ j, j ≠ realBase n+c.val → j ≠ imagBase n+c.val → t.mem j = s.mem j := by
  unfold endPtr dstIm dstRe srcIm start at fit
  have off : imagBase n = realBase n+(n+1)+1 := rfl
  have re := exec_storeFieldAt (w := w) (tmp := 15) g.realPtr idx (by omega) (by decide) out.1
  let a := (s.set 15 (.inl (realBase n+c.val))).write (realBase n+c.val) (.inr y.1)
  have im := exec_storeFieldAt (w := w) (s := a) (tmp := 15) (base := 39) (index := 44)
    (src := 27) (a := imagBase n) (i := c.val) (x := y.2) (by exact g.imagPtr) (by exact idx)
    (by omega) (by decide) (by exact out.2)
  let b := (a.set 15 (.inl (imagBase n+c.val))).write (imagBase n+c.val) (.inr y.2)
  let t := b.set 44 (.inl (c.val+1))
  have inc : Exec (M := Q) w (.op (.alu .wordAdd 44 ![44,35])) b t 1 :=
    exec_wordAdd (u := c.val) (v := 1) (by exact idx) (by exact g.one) (by omega)
  refine ⟨_,re.seq (im.seq inc),⟨g.dim,g.len,g.size,g.one,g.re,g.im,g.realPtr,g.imagPtr,
    g.a,g.b,g.c,g.d,g.ret,g.grid⟩,rfl,?_,?_,?_⟩
  · exact (Function.update_of_ne (by omega : realBase n+c.val ≠ imagBase n+c.val)
      _ _).trans (Function.update_self ..)
  · exact Function.update_self ..
  · exact fun _ h k => (Function.update_of_ne k _ _).trans (Function.update_of_ne h _ _)

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling

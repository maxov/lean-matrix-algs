import Applications.Discrepancy.Gaussian.Sampling.Shift

/-! Form both components in the determinant workspace. The input
and the already computed samples lie below this workspace. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def reSlots : Tabulate 48 := ⟨3,34,35,40,8,10,by decide,by decide⟩
def imSlots : Tabulate 48 := ⟨3,34,35,41,8,10,by decide,by decide⟩
def shift : Prog := .seq (reSlots.program realPart) (imSlots.program imagPart)
def shiftCost (n : ℕ) := (1+(n*n*(8+3+2)+2))+(1+(n*n*(3+3+2)+2))

def High (s t : X) := ∀ i : Fin 48, 32 ≤ i → t.regs i = s.regs i

theorem shift_spec (dim : s.regs 32 = .inl n) (len : s.regs 34 = .inl (n*n))
    (one : s.regs 35 = .inl 1) (re : s.regs 36 = .inl p) (im : s.regs 37 = .inl q)
    (dre : s.regs 40 = .inl r) (dimag : s.regs 41 = .inl u) (val : s.regs 45 = .inr x)
    (mat : Stored s w p q A) (left : p+n*n ≤ r) (right : q+n*n ≤ r)
    (ord : r+n*n ≤ u) (room : u+n*n < 2^w) :
    ∃ t, Exec w shift s t (shiftCost n) ∧ Stored t w r u (scalarR n x-A) ∧ High s t ∧
      ∀ j, j < r → t.mem j = s.mem j := by
  let M := scalarR n x-A
  have fit : n*n < 2^w := by omega
  have small := (Nat.le_mul_self n).trans_lt fit
  obtain ⟨a,real,_,rows,keep,rest⟩ := reSlots.spec (fun i => 32 ≤ i) (b := 8)
    (element := realPart) (z := fun i => .inr (flat M i).1)
    (fun i hi => by change i ≠ 3 ∧ i ≠ 10; omega) (by decide)
    (fun _ => rfl) one len dre fit (by omega) rfl (by
      intro j a g
      have fr : UnchangedOutside s a r j.val := g.rest
      obtain ⟨t,run,out,f⟩ := realPart_spec j ((g.keep 32 (by decide)).trans dim)
        ((g.keep 45 (by decide)).trans val) g.idx ((g.keep 36 (by decide)).trans re)
        small (fr.array mat.re (Or.inl left))
      exact ⟨_,run,out,(f.reg 3 (by decide)).trans g.idx,
        fun i hi => f.reg i (by simp; omega),f.mem_eq⟩)
  have low : UnchangedOutside s a r (n*n) := rest
  obtain ⟨t,imag,_,cols,save,other⟩ := imSlots.spec (fun i => 32 ≤ i) (b := 3)
    (element := imagPart) (z := fun i => .inr (flat M i).2)
    (fun i hi => by change i ≠ 3 ∧ i ≠ 10; omega) (by decide)
    (fun _ => rfl) ((keep 35 (by decide)).trans one) ((keep 34 (by decide)).trans len)
    ((keep 41 (by decide)).trans dimag) fit room.le rfl (by
      intro j y g
      have fr : UnchangedOutside a y u j.val := g.rest
      obtain ⟨z,run,out,f⟩ := imagPart_spec j x g.idx
        ((g.keep 37 (by decide)).trans ((keep 37 (by decide)).trans im))
        (fr.array (low.array mat.im (Or.inl right)) (Or.inl (by omega)))
      exact ⟨_,run,out,(f.reg 3 (by decide)).trans g.idx,
        fun i hi => f.reg i (by simp; omega),f.mem_eq⟩)
  exact ⟨_,real.seq imag,⟨⟨by omega,fun j => (other _ (Or.inl (by omega))).trans (rows j)⟩,
    ⟨room,cols⟩⟩,fun i hi => (save i hi).trans (keep i hi),
    fun j hj => (other j (Or.inl (by omega))).trans (rest j (Or.inl hj))⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling

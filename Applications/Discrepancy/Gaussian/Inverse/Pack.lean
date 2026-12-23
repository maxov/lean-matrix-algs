import Applications.Discrepancy.Gaussian.Inverse.Read

/-! The two passes overwrite only the original component arrays.
In particular, the dimension and both lengths are reused. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def put (dst src : Fin 48) : Prog :=
  Tabulate.program ⟨3,28,25,dst,8,17,by decide,by decide⟩ (read src)

def putTime (n : ℕ) := 1+(n*n*(5+3+2)+2)

theorem put_spec {src dst : Fin 48} {v : Fin (n*n) → ℚ} (sd : 24 ≤ dst) (ss : 24 ≤ src)
    (h : Header s n) (base : s.regs src = .inl p) (out : s.regs dst = .inl q)
    (mat : Half s w p v) (sep : q+n*n ≤ p) :
    ∃ t, Exec w (put dst src) s t (putTime n) ∧ Header t n ∧
      ArrayAt t w q v ∧ UnchangedOutside s t q (n*n) := by
  let u : Tabulate 48 := ⟨3,28,25,dst,8,17,by decide,by decide⟩
  have fit := mat.fit
  obtain ⟨t,run,_,data,f,rest⟩ := u.spec (w := w) (fun i => 24 ≤ i) (b := 5) (element := read src)
    (z := fun i => .inr (v i))
    (fun i hi => by change i ≠ 3 ∧ i ≠ 17; omega) ⟨by change (24 : Fin 48) ≤ 25; decide,by change (24 : Fin 48) ≤ 28; decide,sd⟩
    (fun _ => rfl) h.one h.len out (by omega) (by omega) rfl (by
      intro j d g
      have a : Half d w p v :=
        ⟨fit,fun k => (g.rest _ (Or.inr (by omega))).trans (mat.cell k)⟩
      obtain ⟨e,go,z,fr⟩ := read_spec ss a j g.idx ((g.keep _ ss).trans base)
        ((g.keep _ (by decide)).trans h.dim)
      exact ⟨_,go,z,(fr.reg 3 (by decide)).trans g.idx,
        fun i hi => fr.reg i (by simp; omega),fr.mem_eq⟩)
  exact ⟨_,run,h.keep f,⟨by omega,data⟩,rest⟩

def pack : Prog := .seq (put 26 36) (put 27 37)

theorem pack_spec (h : Header s n) (mat : ArrayAt s w (dest n) (flat (doubled A))) :
    ∃ t, Exec w pack s t (putTime n+putTime n) ∧ Header t n ∧ Stored t w 2 (imag n) A ∧
      ∀ i, i < 2 ∨ i = 2+n*n → t.mem i = s.mem i := by
  obtain ⟨l,r⟩ := halves mat
  have sep : imag n+n*n ≤ dest n := Nat.le_add_right ..
  obtain ⟨a,go,g,re,f⟩ := put_spec (dst := 26) (src := 36) (by decide) (by decide)
    h h.dst h.re l (by unfold imag at sep; omega)
  have r' : Half a w (dest n+(n+n)*n) (flat (A.map Prod.snd)) :=
    ⟨r.fit,fun i => (f _ (Or.inr (by unfold imag at sep; omega))).trans (r.cell i)⟩
  obtain ⟨t,run,z,im,k⟩ := put_spec (dst := 27) (src := 37) (by decide) (by decide)
    g g.lower g.im r' (by omega)
  refine ⟨_,go.seq run,z,⟨k.array re (Or.inl (by unfold imag; omega)),im⟩,fun i hi => ?_⟩
  exact (k i (Or.inl (by unfold imag; omega))).trans (f i (by omega))

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double

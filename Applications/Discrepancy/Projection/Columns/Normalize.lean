import Applications.Discrepancy.Projection.Columns.Loop

/-! Normalize only the successful column. A failed search has a
zero-length output and does not read a column or divide. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def length : Answer d → ℕ
  | none => 0
  | some _ => d

def coords : (z : Answer d) → Fin (length z) → ℚ
  | none => Fin.elim0
  | some (_,x) => x

theorem length_le (z : Answer d) : length z ≤ d := by cases z <;> simp [length]

def divide : Prog := .seq (fetch 38 45) (checkedDiv 8 18 11)
def dest : Tabulate 48 := ⟨3,46,25,41,8,10,by decide,by decide⟩

variable {z : Answer d}

theorem Done.info (h : Done s w p b P z k) :
    s.regs 44 = .inl z.isSome.toNat ∧ s.regs 46 = .inl (length z) := by
  have g := h.hit
  cases z with
  | none => exact g
  | some a => exact ⟨g.1,g.2.1⟩

theorem divide_spec (h : Done s w p b P z k) (hd : d < 2^w)
    (sep : p+d*d ≤ b) (j : Fin (length z))
    (e : dest.Prefix (fun i => 18 ≤ i) s b (fun i => .inr (coords z i)) j.val a) :
    ∃ t, Exec w divide a t 8 ∧ t.regs 8 = .inr (coords z j) ∧ Frame {8,10,11} ∅ a t := by
  cases z with
  | none => exact Fin.elim0 j
  | some z =>
    obtain ⟨c,x⟩ := z
    obtain ⟨_,_,idx,norm,rfl,_⟩ := h.hit
    have other : UnchangedOutside s a b j.val := e.rest
    obtain ⟨t,run,u,_,f⟩ := fetch_spec (c := c) (ptr := 38) (col := 45) j hd hd
      ((e.keep 27 (by decide)).trans h.cols) e.idx ((e.keep 45 (by decide)).trans idx)
      ((e.keep 38 (by decide)).trans h.ptr) (other.array h.proj (Or.inl sep)) (by decide)
    obtain ⟨l,div,val,_⟩ := checkedDiv_spec (flag := 11) w u
      ((f.reg 18 (by decide)).trans ((e.keep 18 (by decide)).trans norm)) (by decide) (by decide)
    have step : Exec w divide a l 8 := run.seq div
    refine ⟨_,step,?_,Frame.scratch step.within _ (by decide)⟩
    change l.regs 8 = .inr ((maxAbs (P.col c))⁻¹ * P j c)
    rw [val,div_eq_mul_inv,mul_comm]

def normTime (k : ℕ) := 1+(k*(8+3+2)+2)

theorem normalize_spec (h : Done s w p b P z k) (sep : p+d*d ≤ b) (fit : b+d < 2^w) :
    ∃ t, Exec w (dest.program divide) s t (normTime (length z)) ∧
      ArrayAt t w b (coords z) ∧ ∀ i : Fin 48, 18 ≤ i → t.regs i = s.regs i := by
  have := length_le z
  obtain ⟨t,run,_,out,regs,_⟩ := dest.spec (w := w) (fun i => 18 ≤ i) (b := 8) (element := divide)
    (z := fun i => .inr (coords z i)) (fun i hi => by change i ≠ 3 ∧ i ≠ 10; omega) (by decide)
    (fun _ => rfl) h.one h.info.2 h.out (by omega) (by omega) rfl (by
      intro j a g
      obtain ⟨u,run,val,fr⟩ := divide_spec h (by omega) sep j g
      exact ⟨_,run,val,(fr.reg 3 (by decide)).trans g.idx,
        fun i hi => fr.reg i (by simp; omega),fr.mem_eq⟩)
  exact ⟨_,run,⟨by omega,out⟩,regs⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

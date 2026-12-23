import Applications.Cut.Nonuniform.Projection.Sum

/-! Read a Boolean word and compute its sign in the field. No signed
coefficients are supplied as part of the tape. -/
namespace SC.Project
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w p q r i t : ℕ} {s a b : Scores.State} {v : Fin n → Fin m → ℚ}
    {e : Fin m → Bool} {x y : Fin n}

def matrix (v : Fin n → Fin m → ℚ) := Matrix.of fun u x => v x u

structure InputAt (s : Scores.State) (w p : ℕ) (v : Fin n → Fin m → ℚ) : Prop where
  one : s.regs 1 = .inl 1
  dim : s.regs 2 = .inl n
  len : s.regs 3 = .inl m
  src : s.regs 4 = .inl p
  fn : n < 2^w
  fm : m < 2^w
  mat : ArrayAt s w p (flat (matrix v))

structure TapeAt (s : Scores.State) (w q : ℕ) (e : Fin m → Bool) : Prop where
  bits : s.regs 5 = .inl q
  unit : s.regs 7 = .inr 1
  fit : q+m < 2^w
  cell : ∀ u : Fin m, s.mem (q+u.val) = .inl (e u).toNat

theorem InputAt.keep (h : InputAt s w p v) (f : Frame Work ∅ s a) : InputAt a w p v :=
  ⟨(f.reg 1 (by decide)).trans h.one,(f.reg 2 (by decide)).trans h.dim,
    (f.reg 3 (by decide)).trans h.len,(f.reg 4 (by decide)).trans h.src,h.fn,h.fm,h.mat.keep f.mem_eq⟩

theorem TapeAt.keep (h : TapeAt s w q e) (f : Frame Work ∅ s a) : TapeAt a w q e :=
  ⟨(f.reg 5 (by decide)).trans h.bits,(f.reg 7 (by decide)).trans h.unit,h.fit,
    fun i => (congrFun f.mem_eq _).trans (h.cell i)⟩

theorem InputAt.cell (h : InputAt s w p v) (u : Fin m) (x : Fin n) :
    s.mem (p+(x.val+n*u.val)) = .inr (v x u) :=
  (h.mat.cell (finProdFinEquiv (u,x))).trans (congrArg Sum.inr (flat_apply (matrix v) u x))

def signed : Block :=
  .seq (.op (.alu .wordMul 20 ![2,19])) <| .seq (.op (.alu .wordAdd 20 ![15,20])) <|
  .seq (loadAt 20 20 4 20) <| .seq (loadAt 21 21 5 19) <|
  .seq (.op (.alu .toField 21 ![21])) <| .seq (.op (.alu .add 21 ![21,21])) <|
  .seq (.op (.alu .sub 21 ![21,7])) (.op (.alu .mul 20 ![21,20]))

theorem signed_spec (u : Fin m) (h : InputAt s w p v) (g : TapeAt s w q e)
    (row : s.regs 15 = .inl x.val) (idx : s.regs 19 = .inl u.val) :
    ∃ a, Exec w signed s a 10 ∧ a.regs 20 = .inr (rationalSign (e u) * v x u) ∧
      Frame Temp ∅ s a := by
  have off := offset_lt u x
  have fit := h.mat.fit
  have tape := g.fit
  have bit : (e u).toNat < 2^w := by
    have := Nat.zero_lt_of_lt u.isLt
    exact lt_of_le_of_lt (by cases e u <;> simp; omega) h.fm
  let z : ℚ := (e u).toNat
  have eq : rationalSign (e u) = z+z-1 := by unfold z; cases e u <;> norm_num [rationalSign]
  rw [eq]
  have aux : ∃ a, Exec w signed s a 10 ∧ a.regs 20 = .inr ((z+z-1)*v x u) :=
    ⟨_,thenDo 9 (exec_wordMul h.dim idx h.fn (u.isLt.trans h.fm) (by omega)) <|
      thenDo 8 (exec_wordAdd (u := x.val) (v := n*u.val) (by exact row) rfl (by omega)) <|
      thenDo 6 (exec_loadFieldAt (a := p) (i := x.val+n*u.val) (by exact h.src) rfl
        (by omega) (by exact h.cell u x)) <|
      thenDo 4 (exec_loadWordAt (a := q) (i := u.val) (by exact g.bits) (by exact idx)
        (by omega) bit (by exact g.cell u)) <|
      thenDo 3 (exec_toField (i := (e u).toNat) rfl bit) <|
      thenDo 2 (exec_add (x := z) (y := z) rfl rfl) <|
      thenDo 1 (exec_sub (x := z+z) (y := 1) rfl (by exact g.unit))
        (exec_mul (x := z+z-1) (y := v x u) rfl rfl),rfl⟩
  obtain ⟨a,run,out⟩ := aux
  exact ⟨a,run,out,Frame.scratch run.within _ (by decide)⟩

def projection (v : Fin n → Fin m → ℚ) (e : Fin m → Bool) := fun x => rationalProj (v x) e

theorem projection_spec (h : InputAt s w p v) (g : TapeAt s w q e) (idx : s.regs 15 = .inl x.val) :
    ∃ a, Exec w (total signed) s a (1+(1+(m*(10+2+2)+2))) ∧
      a.regs 18 = .inr (projection v e x) ∧ Frame Work ∅ s a :=
  total_spec (fun u => rationalSign (e u)*v x u) h.one h.len h.fm fun u _ f j =>
    signed_spec u (h.keep f) (g.keep f) ((f.reg 15 (by decide)).trans idx) j

end SC.Project

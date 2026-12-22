import Algorithms.Solvers.Richardson.Dense.Input

/-! One Richardson step is the composition of a matrix-vector product, a scaled residual
and an in-place addition. Only the iterate and one scratch vector can change in memory. -/
namespace MatrixAlgorithms.Richardson
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {a : Input} {w i : ℕ} {s t : D}

/-- The two writable vectors. The input length, matrix and right-hand side stay live. -/
def writable (a : Input) : Set ℕ := {j |
  (1 ≤ j ∧ j < 1 + a.n) ∨ (tmp a ≤ j ∧ j < tmp a + a.n)}

abbrev Changes (a : Input) : D → D → Prop := Frame Set.univ (writable a)

theorem scratch_frame (h : Outside s t (tmp a) a.n) : Changes a s t := by
  refine ⟨by simp, ?_⟩
  intro j hj
  simp only [writable, Set.mem_ofPred_eq] at hj
  exact h _ (by omega)

abbrev Persistent (l : Reg) := Stable l ∧ l ≠ 5

theorem Fixed.transfer (h : Fixed w a i s) (keep : ∀ l, Persistent l → t.regs l = s.regs l)
    (frame : Changes a s t) : Fixed w a i t := by
  have off := offsets a
  refine ⟨⟨⟨(keep 1 (by decide)).trans h.one, (keep 2 (by decide)).trans h.len⟩,
    (keep 0 (by decide)).trans h.zero, (keep 6 (by decide)).trans h.scratch,
    (keep 7 (by decide)).trans h.eta, (keep 12 (by decide)).trans h.rows,
    (keep 15 (by decide)).trans h.bptr, (keep 16 (by decide)).trans h.count,
    (keep 17 (by decide)).trans h.idx, (keep 18 (by decide)).trans h.matrix⟩,
    (frame.mem 0 ?_).trans h.lenCell, ?_, ?_, h.room, h.fits⟩
  · simp only [writable, Set.mem_ofPred_eq]; omega
  · intro j l
    have bound := Nat.mul_le_mul_right (a.n+1) j.isLt
    rw [Nat.succ_mul] at bound
    exact (frame.mem _ (by simp only [writable, Set.mem_ofPred_eq]; omega)).trans (h.mat j l)
  · intro j
    exact (frame.mem _ (by simp only [writable, Set.mem_ofPred_eq]; omega)).trans (h.b j)

/-- Select the operand pointers in 4 and 5. These two register moves are charged. -/
def point (l r : Reg) : Block := .seq (.op (.copy 4 l)) (.op (.copy 5 r))
def pointed (s : D) (p q : ℕ) := (s.set 4 (.inl p)).set 5 (.inl q)

theorem point_spec {l r : Reg} {p q : ℕ} (h : Fixed w a i s)
    (hl : s.regs l = .inl p) (hr : s.regs r = .inl q) (ne : r ≠ 4)
    (hp : p < 2^w) (hq : q < 2^w) :
    Exec w (point l r) s (pointed s p q) 2 ∧ Fixed w a i (pointed s p q) := by
  refine ⟨(exec_copy (dst := 4) hl hp).seq (exec_copy (a := r) (dst := 5) ?_ hq),
    h.transfer ?_ ⟨by simp, fun _ _ => rfl⟩⟩
  · simp [Data.set, ne, hr]
  · intro j hj
    simp [pointed, Data.set, hj.1.2.1, hj.2]

theorem keep_iterate {x : Vec a.n} (h : Holds s 1 x) (rest : Outside s t (tmp a) a.n) :
    Holds t 1 x := by
  have off := offsets a
  exact fun j => (rest _ (by omega)).trans (h j)

def image : Block := .seq (point 18 1) mv
def residual : Block := .seq (point 6 15) (.seq subFrom scale)
def accumulate : Block := .seq (point 1 6) add

theorem image_spec (a : Input) (i : ℕ) : Realizes image (live a i) (pending a i)
    (fun x => (x, a.A.mulVec x)) (fun _ => 2 + (1 + (a.n * (9*a.n+11) + 2))) (Changes a) := by
  rintro w x s ⟨h, hx⟩
  have off := offsets a
  have room := h.room
  obtain ⟨start, hs⟩ := point_spec h h.matrix h.one (by decide) (by omega) (by omega)
  obtain ⟨t, run, _, data, keep, rest⟩ := mv_spec hs.toBounds hs.rows rfl rfl hs.scratch
    (by omega : base a + a.n*(a.n+1) ≤ tmp a) (by omega : 1+a.n ≤ tmp a)
    room hs.mat (x := x) (by exact hx)
  have frame := scratch_frame rest
  exact ⟨t, start.within.seq run, ⟨hs.transfer (fun j hj => keep j hj.1) frame,
    keep_iterate hx (by exact rest), data⟩, ⟨by simp, frame.mem⟩⟩

theorem residual_spec (a : Input) (i : ℕ) : Realizes residual (pending a i) (pending a i)
    (fun v => (v.1, a.rate • (a.b - v.2)))
    (fun _ => 2 + ((1 + (a.n*10+2)) + (1 + (a.n*8+2)))) (Changes a) := by
  rintro w ⟨x,y⟩ s ⟨h, hx, hy⟩
  have off := offsets a
  have room := h.room
  obtain ⟨start, hs⟩ := point_spec h h.scratch h.bptr (by decide) (by omega) (by omega)
  obtain ⟨t, diff, _, data, keep, rest⟩ := subFrom_spec hs.toBounds rfl rfl
    (by omega : a.n < 2^w) (by omega : tmp a+a.n ≤ 2^w) (by omega : rhs a+a.n ≤ 2^w)
    (by omega) (x := y) (by exact hy) hs.b
  have h₁ := hs.transfer (fun j hj => keep j hj.1.1) (scratch_frame rest)
  have left : t.regs 4 = .inl (tmp a) := keep 4 (by decide)
  obtain ⟨u, mul, _, scaled, saved, rest'⟩ := scale_spec h₁.toBounds left h₁.eta
    (by omega : a.n < 2^w) (by omega) data
  have h₂ := h₁.transfer (fun j hj => saved j hj.1.1) (scratch_frame rest')
  have outside : Outside s u (tmp a) a.n := fun j hj => (rest' j hj).trans (rest j hj)
  exact ⟨u, (start.seq (diff.seq mul)).within, ⟨h₂, keep_iterate hx outside, scaled⟩,
    scratch_frame outside⟩

theorem accumulate_spec (a : Input) (i : ℕ) : Realizes accumulate (pending a i) (live a i)
    (fun v => v.1 + v.2) (fun _ => 2 + (1 + (a.n*10+2))) (Changes a) := by
  rintro w ⟨x,y⟩ s ⟨h, hx, hy⟩
  have off := offsets a
  have room := h.room
  obtain ⟨start, hs⟩ := point_spec h h.one h.scratch (by decide) (by omega) (by omega)
  obtain ⟨t, run, _, data, keep, rest⟩ := Kernel.add_spec hs.toBounds rfl rfl
    (by omega : a.n < 2^w) (by omega : 1+a.n ≤ 2^w) (by omega : tmp a+a.n ≤ 2^w)
    (by omega) (x := x) (y := y) (by exact hx) (by exact hy)
  have frame : Changes a (pointed s 1 (tmp a)) t := by
    refine ⟨by simp, ?_⟩
    intro j hj
    simp only [writable, Set.mem_ofPred_eq] at hj
    exact rest _ (by omega)
  exact ⟨t, (start.seq run).within, ⟨hs.transfer (fun j hj => keep j hj.1.1) frame, data⟩,
    ⟨by simp, frame.mem⟩⟩

def step (a : Input) (x : Vec a.n) := x + a.rate • (a.b - a.A.mulVec x)
def stepProgram : Block := .seq image (.seq residual accumulate)
def stepCost (n : ℕ) := 9*n^2 + 39*n + 18

theorem step_spec (a : Input) (i : ℕ) : Realizes stepProgram (live a i) (live a i) (step a)
    (fun _ => stepCost a.n) (Changes a) := by
  have join : ∀ s t u, Changes a s t → Changes a t u → Changes a s u :=
    fun _ _ _ h g => h.trans g
  apply ((image_spec a i).comp ((residual_spec a i).comp (accumulate_spec a i) join) join).mono
  intro x
  unfold stepCost
  exact le_of_eq (by ring)

end
end MatrixAlgorithms.Richardson

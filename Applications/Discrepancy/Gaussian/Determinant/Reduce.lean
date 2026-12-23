import Applications.Discrepancy.Gaussian.Determinant.Write

/-! The prefix contains exactly the entries of the reduced table.
Confinement to the two output arrays keeps both input arrays readable,
including when their physical order reverses between stages. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

abbrev changeRegs : Set (Fin 48) := {l | l = 3 ∨ l ∈ scratch}
def target (r u k : ℕ) : Set ℕ :=
  {j | r ≤ j ∧ j < r+k ∨ u ≤ j ∧ j < u+k}

structure Written (s : X) (r u : ℕ) (A : Table n) (i : ℕ) (t : X) : Prop where
  idx : t.regs 3 = .inl i
  cells : ∀ j : Fin (n*n), j.val < i →
    t.mem (r+j.val) = .inr (flat A j).1 ∧ t.mem (u+j.val) = .inr (flat A j).2
  other : Frame (M := Q) changeRegs (target r u (n*n)) s t

theorem Stage.preserve (h : Stage s p q r u B c)
    (f : Frame (M := Q) changeRegs (target r u (n*n)) s t) : Stage t p q r u B c :=
  ⟨h.args.keep (fun i hi => f.reg i (by simp [changeRegs,scratch]; omega)),h.ne,
    ⟨(f.reg 18 (by decide)).trans h.pivot.1,(f.reg 19 (by decide)).trans h.pivot.2⟩,
    (f.reg 20 (by decide)).trans h.idx,(f.reg 21 (by decide)).trans h.dim,
    (f.reg 22 (by decide)).trans h.count,(f.reg 25 (by decide)).trans h.row⟩

theorem step_spec (sp : Space w lo hi p q r u (n+1)) (h : Stage s p q r u B c)
    (mat : Stored s w p q B) (g : Written s r u (next B c) i a) (lt : i < n*n) :
    ∃ t, ExecWithin w emit a t 46 ∧ Written s r u (next B c) (i+1) t := by
  have disj := sp.disjoint
  have pq := sp.ordered
  have ru := sp.outOrder
  have ord := sp.swap.ordered
  have small : n*n ≤ (n+1)*(n+1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  have data : Stored a w p q B := by
    refine ⟨⟨mat.re.fit,fun j => (g.other.mem _ ?_).trans (mat.re.cell j)⟩,
      ⟨mat.im.fit,fun j => (g.other.mem _ ?_).trans (mat.im.cell j)⟩⟩
    all_goals simp [target]; omega
  obtain ⟨t,run,idx,x,y,f⟩ := emit_spec ⟨i,lt⟩ sp (h.preserve g.other) data g.idx
  refine ⟨_,run,idx,?_,g.other.trans (f.mono Set.Subset.rfl ?_)⟩
  · intro j hj
    by_cases e : j.val = i
    · have eq : j = ⟨i,lt⟩ := Fin.ext e
      rw [eq]
      exact ⟨x,y⟩
    obtain ⟨a,b⟩ := g.cells j (by omega)
    exact ⟨(f.mem _ (by simp; omega)).trans a,(f.mem _ (by simp; omega)).trans b⟩
  · intro j hj
    simp [target] at hj ⊢
    omega

def reduce : Prog := .seq (.op (.const 3 (.word 0))) (.loop (belowLength 3 22) emit)
def reduceCost (n : ℕ) := 1+(n*n*(46+2)+2)

theorem reduce_spec (sp : Space w lo hi p q r u (n+1)) (h : Stage s p q r u B c)
    (mat : Stored s w p q B) :
    ∃ t, ExecWithin w reduce s t (reduceCost n) ∧ Stored t w r u (next B c) ∧
      Frame (M := Q) changeRegs (target r u (n*n)) s t := by
  have start : Written s r u (next B c) 0 (s.set 3 (.inl 0)) :=
    ⟨rfl,fun _ hj => False.elim (by omega),
      (Frame.set ..).mono (by intro i hi; simp [changeRegs] at hi ⊢; exact Or.inl hi)
        (Set.empty_subset _)⟩
  obtain ⟨t,run,g⟩ := scan 3 22 sp.swap.square (Written s r u (next B c))
    (fun _ _ x => ⟨x.idx,(h.preserve x.other).count⟩) start
    (fun _ _ x hi => step_spec sp h mat x hi)
  have room := sp.swap.high.trans_lt sp.fit
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq run,
    ⟨⟨sp.swap.ordered.trans_lt ((Nat.le_add_right ..).trans_lt room),fun j => (g.cells j j.isLt).1⟩,
     ⟨room,fun j => (g.cells j j.isLt).2⟩⟩,g.other⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM

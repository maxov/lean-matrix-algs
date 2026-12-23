import Applications.Cut.Nonuniform.Batch.Call

/-! The outer loop invariant records the exact matrix prefix in memory.
Neither the number of scales nor the number of trials has to be positive. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


structure Prefix (w : ℕ) (a : Input) (i : ℕ) (s : X) : Prop extends Ready s w a where
  idx : s.regs 47 = .inl i
  done : ∀ u : Fin a.m, u.val < i → ∀ x : Fin a.n,
    s.mem (row a u.val+x.val) = .inr (scores a u x)

theorem Ready.advance (h : Ready s w a) (i : ℕ) : Ready (s.set 47 (.inl i)) w a :=
  h.keep (p := rows a)
    (fun _ _ _ => Function.update_of_ne (by omega) _ _)
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩ le_rfl

def step : Prog := .seq call (.op (.alu .wordAdd 47 ![47,29]))

theorem step_spec (h : Prefix w a i s) (hi : i < a.m) :
    ∃ b, ExecWithin w step s b (cost a+1) ∧ Prefix w a (i+1) b := by
  let u : Fin a.m := ⟨i,hi⟩
  obtain ⟨b,run,g,num,out,mem⟩ := call_spec (u := u) h.toReady h.idx
  refine ⟨_,run.seq (exec_wordAdd num g.regs.one (Nat.lt_of_le_of_lt hi h.fit.small)).within,
    g.advance (i+1),rfl,?_⟩
  intro v hv x
  by_cases eq : v = u
  · subst v; exact out.cell x
  have lt : v.val < i := by
    have ne : v.val ≠ i := fun e => eq (Fin.ext e)
    omega
  have le := Nat.mul_le_mul_right a.n lt
  rw [Nat.succ_mul] at le
  have lo := above a
  have up := earlier a
  exact (mem _ (by unfold row; omega) (by change row a v.val+x.val < row a i; unfold row; omega)).trans (h.done v lt x)

def loop : Prog := .seq (.op (.const 47 (.word 0))) (.loop (belowLength 47 46) step)
def loopCost (a : Input) := 1+(a.m*(cost a+1+2)+2)

theorem loop_spec (h : Ready s w a) :
    ∃ b, ExecWithin w loop s b (loopCost a) ∧ Ready b w a ∧
      ArrayAt (view b) w (rows a) (flat (scores a)) := by
  have start : Prefix w a 0 (s.set 47 (.inl 0)) :=
    ⟨h.advance 0,rfl,fun _ hi => False.elim (by omega)⟩
  obtain ⟨b,run,g⟩ := scan 47 46 h.fit.small (Prefix w a) (fun _ _ g => ⟨g.idx,g.regs.num⟩)
    start (fun _ _ g hi => step_spec g hi)
  refine ⟨b,(exec_word (Nat.two_pow_pos w)).within.seq run,g.toReady,h.fit.fits,?_⟩
  intro v
  have e : v.modNat.val+a.n*v.divNat.val = v.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply v)
  have eq : rows a+v.val = row a v.divNat.val+v.modNat.val := by
    unfold row
    rw [mul_comm v.divNat.val a.n]
    omega
  rw [eq]
  exact g.done v.divNat v.divNat.isLt v.modNat

end SC.BatchRAM

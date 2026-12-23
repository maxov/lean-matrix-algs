import Applications.Cut.Nonuniform.Score.Winner

/-! Prepare the output pointer and test one membership. If no candidate
survived, take address zero and perform no score loads. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}
variable {S : Finset (Fin n)}

def indicator (S : Finset (Fin n)) (i : Fin n) : ℚ := if i ∈ S then 1 else 0

def bit : Block :=
  .branch (.test .lt ![8,23])
    (.seq (loadAt 11 11 26 4) (.branch (.test .lt ![25,11])
      (.op (.const 11 (.rational 1))) (.op (.const 11 (.rational 0)))))
    (.op (.const 11 (.rational 0)))

def pointOutput : Block :=
  .branch (.test .lt ![8,23]) .skip (.op (.const 26 (.word 0)))

def Readable (a : State) (p : ℕ) (S : Finset (Fin n)) (i : Fin n) : Prop :=
  (a.regs 23 = .inr 0 ∧ i ∉ S) ∨
  (a.regs 23 = .inr 1 ∧ ∃ x t : ℚ, a.mem (p+i.val) = .inr x ∧ a.regs 25 = .inr t ∧
    (i ∈ S ↔ t < x))

theorem Readable.keep {i : Fin n} (h : Readable s p S i)
    (a : d.regs 23 = s.regs 23) (b : d.regs 25 = s.regs 25)
    (c : d.mem (p+i.val) = s.mem (p+i.val)) : Readable d p S i := by
  simpa only [Readable,a,b,c] using h

theorem pointOutput_spec (old : Winner s w C D S) (zero : s.regs 8 = .inr 0) (fit : n < 2^w) :
    ∃ d p, ExecWithin w pointOutput s d 3 ∧ d.regs 26 = .inl p ∧ p+n < 2^w ∧
      ∀ i, Readable d p S i := by
  cases old with
  | empty flag =>
    refine ⟨_,0,⟨3,le_rfl,.branch_neg ((lt_eval w zero flag).trans (by simp))
      (exec_word (Nat.two_pow_pos _))⟩,rfl,by omega,fun i => .inl ⟨flag,by simp⟩⟩
  | found flag price th ptr data eq pos =>
    subst S
    refine ⟨s,_,⟨1,by decide,.branch_pos ((lt_eval w zero flag).trans (by norm_num)) .skip⟩,
      ptr,data.fit,fun i => .inr ⟨flag,_,_,data.cell i,th,?_⟩⟩
    simp [rationalAbove]

theorem bit_spec (i : Fin n) (h : Readable s p S i) (ptr : s.regs 26 = .inl p)
    (idx : s.regs 4 = .inl i.val) (zero : s.regs 8 = .inr 0) (fit : p+n < 2^w) :
    ∃ d, ExecWithin w bit s d 6 ∧ d.regs 11 = .inr (indicator S i) := by
  rcases h with ⟨flag,no⟩|⟨flag,x,t,cell,th,iff⟩
  · rw [indicator,ite_eq_right no]
    exact ⟨_,⟨3,by decide,.branch_neg ((lt_eval w zero flag).trans (by simp)) exec_zero⟩,rfl⟩
  have yes := (lt_eval w zero flag).trans (show _ = some true by norm_num)
  have read := exec_loadFieldAt (dst := 11) (tmp := 11) ptr idx (show p+i.val < 2^w by omega) cell
  have test := lt_eval w (s := (s.set 11 (.inl (p+i.val))).set 11 (.inr x))
    (a := 25) (b := 11) (x := t) (y := x) th rfl
  rw [indicator]
  split
  · rename_i hit
    exact ⟨_,⟨5,by decide,.branch_pos yes
      (read.seq (.branch_pos (test.trans (by simp [iff.mp hit])) exec_one))⟩,rfl⟩
  · rename_i miss
    exact ⟨_,⟨6,le_rfl,.branch_pos yes
      (read.seq (.branch_neg (test.trans (by simp [mt iff.mpr miss])) exec_zero))⟩,rfl⟩

end SC.Scores

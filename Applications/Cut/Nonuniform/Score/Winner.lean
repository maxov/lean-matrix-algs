import Applications.Cut.Nonuniform.Score.Row

/-! The winner is a pointer and a threshold. A zero flag means that no
trial so far had a positive-demand candidate. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}

inductive Winner (s : State) (w : ℕ) (C D : Fin n → Fin n → ℚ) : Finset (Fin n) → Prop
  | empty (flag : s.regs 23 = .inr 0) : Winner s w C D ∅
  | found {S : Finset (Fin n)} {r : ℕ} {f : Fin n → ℚ} {t : ℚ}
      (flag : s.regs 23 = .inr 1)
      (price : s.regs 24 = .inr (rationalCutCost C S / rationalCutCost D S))
      (th : s.regs 25 = .inr t) (ptr : s.regs 26 = .inl r)
      (data : ArrayAt s w r f) (eq : S = rationalAbove f t) (pos : 0 < rationalCutCost D S) :
      Winner s w C D S

theorem Winner.keep {R : Set (Fin 28)} {S : Finset (Fin n)} (h : Winner s w C D S)
    (fr : Frame R ∅ s d) (skip : 23 ∉ R ∧ 24 ∉ R ∧ 25 ∉ R ∧ 26 ∉ R) : Winner d w C D S := by
  obtain ⟨a,b,c,e⟩ := skip
  cases h with
  | empty flag => exact .empty ((fr.reg 23 a).trans flag)
  | found flag price th ptr data eq pos =>
    exact .found ((fr.reg 23 a).trans flag) ((fr.reg 24 b).trans price)
      ((fr.reg 25 c).trans th) ((fr.reg 26 e).trans ptr) (data.keep fr.mem_eq) eq pos

def install : Block :=
  .seq (.op (.const 23 (.rational 1))) <| .seq (.op (.alu .add 24 ![17,8])) <|
  .seq (.op (.alu .add 25 ![18,8])) (.op (.copy 26 4))

def select : Block :=
  .branch (.test .lt ![8,16])
    (.branch (.test .lt ![8,23]) (.branch (.test .lt ![24,17]) .skip install) install)
    .skip

theorem select_spec {S : Finset (Fin n)} (zero : s.regs 8 = .inr 0)
    (ptr : s.regs 4 = .inl r) (data : ArrayAt s w r f)
    (old : Winner s w C D S) (cur : Saved s (least (candidates C D f n))) :
    ∃ d, ExecWithin w select s d 8 ∧ Winner d w C D (better C D (rationalSweep C D f) S) := by
  rw [← side_eq]
  generalize hk : least (candidates C D f n) = k at cur ⊢
  cases k with
  | none =>
    have test := lt_eval (b := 16) (y := 0) w zero cur
    have h : rationalCutCost D ∅ = 0 := by simp [rationalCutCost]
    rw [side,better,ite_eq_right (by simp [h])]
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp)) .skip⟩,old⟩
  | some k =>
    obtain ⟨pos,eq⟩ := valid C D f k hk
    obtain ⟨flag,hc,ht⟩ := cur
    have test := (lt_eval w zero flag).trans (show _ = some true by norm_num)
    have fit := data.fit
    have put : ∃ d, Exec w install s d 4 ∧ Winner d w C D (rationalAbove f (ofLex k).2) := by
      refine ⟨_,thenDo 3 exec_one <| thenDo 2 (exec_add (by exact hc) (by exact zero)) <|
        thenDo 1 (exec_add (by exact ht) (by exact zero)) (exec_copy (by exact ptr) (by omega)),
        .found rfl ?_ ?_ rfl ⟨data.fit,data.cell⟩ rfl pos⟩ <;> simp [Data.set,eq]
    obtain ⟨d,run,ok⟩ := put
    rw [side,better]
    cases old with
    | empty h =>
      have falseTest := lt_eval w zero h
      rw [ite_eq_left ⟨pos,Or.inl (by simp [rationalCutCost])⟩]
      exact ⟨d,⟨7,by decide,.branch_pos test (.branch_neg (falseTest.trans (by simp)) run)⟩,ok⟩
    | found flag price th prev arr e hp =>
      have found := (lt_eval w zero flag).trans (show _ = some true by norm_num)
      have cmp := lt_eval w price hc
      rw [eq] at cmp
      split
      · rename_i yes
        have h := (div_le_div_iff₀ pos hp).mpr (yes.2.resolve_left hp.not_ge)
        exact ⟨d,⟨8,le_rfl,.branch_pos test (.branch_pos found
          (.branch_neg (cmp.trans (by simp [h.not_gt])) run))⟩,ok⟩
      · rename_i no
        have h := lt_of_not_ge (mt (div_le_div_iff₀ pos hp).mp
          (fun hh => no ⟨pos,Or.inr hh⟩))
        exact ⟨s,⟨3,by decide,.branch_pos test (.branch_pos found
          (.branch_pos (cmp.trans (by simp [h])) .skip))⟩,.found flag price th prev arr e hp⟩

end SC.Scores

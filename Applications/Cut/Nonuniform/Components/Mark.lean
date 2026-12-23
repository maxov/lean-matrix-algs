import Applications.Cut.Nonuniform.Components.Data

/-! A directed visit inspects capacity in both orientations. No weight
sign hypothesis is needed to implement the search. -/
namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic SC.Component
open MatrixAlgorithms.Dense

variable {n w r : ℕ} {s d : State} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)}

def touch : Block :=
  .branch (.test .lt ![8,13]) (.branch (.test .lt ![8,14]) mark
    (.branch (.test .lt ![8,15]) mark .skip)) .skip

theorem touch_spec (h : Layout s w r C D) (a : ArrayAt s w r (indicator S)) (x y : Fin n)
    (idx : s.regs 12 = .inl y.val) (seen : s.regs 13 = .inr (indicator S x))
    (xy : s.regs 14 = .inr (C x y)) (yx : s.regs 15 = .inr (C y x)) :
    ∃ d, ExecWithin w touch s d 6 ∧ ArrayAt d w r (indicator (visit C S x y)) ∧
      ∀ i < r, d.mem i = s.mem i := by
  have test := lt_eval w h.zero seen
  have left := lt_eval w h.zero xy
  have right := lt_eval w h.zero yx
  obtain ⟨d,put,out,mem⟩ := mark_spec h a y idx
  unfold visit link
  by_cases hx : x ∈ S
  · rw [show decide (0 < indicator S x) = true by simp [indicator,hx]] at test
    by_cases xy : 0 < C x y
    · rw [dite_eq_left ⟨hx,Or.inl xy⟩]
      exact ⟨d,⟨4,by decide,.branch_pos test (.branch_pos (left.trans (by simp [xy])) put)⟩,
        out,mem⟩
    rw [decide_eq_false xy] at left
    by_cases yx : 0 < C y x
    · rw [dite_eq_left ⟨hx,Or.inr yx⟩]
      exact ⟨d,⟨6,le_rfl,.branch_pos test (.branch_neg left
        (.branch_pos (right.trans (by simp [yx])) put))⟩,out,mem⟩
    rw [dite_eq_right (by simp [xy,yx])]
    exact ⟨s,⟨5,by decide,.branch_pos test (.branch_neg left
      (.branch_neg (right.trans (by simp [yx])) .skip))⟩,a,fun _ _ => rfl⟩
  rw [dite_eq_right (by simp [hx])]
  exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [indicator,hx])) .skip⟩,a,fun _ _ => rfl⟩

def fetch : Block :=
  .seq (.op (.alu .wordDiv 11 ![10,2])) <| .seq (.op (.alu .wordMod 12 ![10,2])) <|
  .seq (loadAt 13 13 4 11) <| .seq (loadAt 14 14 5 10) <|
  .seq (.op (.alu .wordMul 16 ![2,12])) <| .seq (.op (.alu .wordAdd 16 ![11,16]))
    (loadAt 15 15 5 16)

theorem fetch_spec (h : Layout s w r C D) (a : ArrayAt s w r (indicator S))
    (i : Fin (n*n)) (idx : s.regs 10 = .inl i.val) :
    ∃ d, Exec w fetch s d 10 ∧ d.regs 12 = .inl i.modNat.val ∧
      d.regs 13 = .inr (indicator S i.divNat) ∧ d.regs 14 = .inr (C i.divNat i.modNat) ∧
      d.regs 15 = .inr (C i.modNat i.divNat) := by
  have room := h.room
  have fit := h.cs.fit
  have x := i.divNat.isLt
  have y := i.modNat.isLt
  have pos : 0 < n := by omega
  have bound := offset_lt i.modNat i.divNat
  have cell := h.cs.cell (finProdFinEquiv (i.modNat,i.divNat))
  rw [flat_apply] at cell
  refine ⟨_,thenDo 9 (exec_wordDiv idx h.size (by omega) (by omega) pos) <|
    thenDo 8 (exec_wordMod (i := i.val) (j := n) (by exact idx) (by exact h.size)
      (by omega) (by omega) pos) <|
    thenDo 6 (exec_loadFieldAt (i := i.divNat.val) (by exact h.ptr) rfl (by omega)
      (a.cell i.divNat)) <|
    thenDo 4 (exec_loadFieldAt (by exact h.cap) (by exact idx) (by omega) (h.cs.cell i)) <|
    thenDo 3 (exec_wordMul (i := n) (j := i.modNat.val) (by exact h.size) rfl
      (by omega) (by omega) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := i.divNat.val) (v := n*i.modNat.val) rfl rfl (by omega))
      (exec_loadFieldAt (i := i.divNat.val+n*i.modNat.val) (by exact h.cap) rfl (by omega) cell),
    rfl,rfl,rfl,rfl⟩

end SC.Scores.Component

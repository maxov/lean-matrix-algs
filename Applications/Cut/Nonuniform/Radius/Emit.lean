import Applications.Cut.Nonuniform.Radius.Min

/-! Store the chosen radius, raise the threshold by the factor eight,
and find the next scale. Earlier output cells are never rescanned. -/
namespace SC.Radii
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n i j p w r : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {lo z q : ℚ}

def emit : Block :=
  .seq (storeAt 10 11 5 12) <| .seq (.op (.alu .mul 9 ![7,10])) <|
    .seq (.op (.alu .wordAdd 12 ![12,1])) search

theorem emit_spec (h : Progress s a w p r d i) (hi : i < (rationalScales d).card)
    (sep : p+n*n ≤ r) (fit : r+(rationalScales d).card < 2^w) :
    ∃ b, ExecWithin w emit a b (2+(1+(1+searchCost n))) ∧ Progress s b w p r d (i+1) := by
  let u : Fin (rationalScales d).card := ⟨i,hi⟩
  let q := atRank d u
  have v : a.regs 10 = .inr q := h.more hi
  have put := exec_storeFieldAt (w := w) (tmp := 11) h.dst h.count (by omega) (by decide) v
  let b := (a.set 11 (.inl (r+i))).write (r+i) (.inr q)
  let c := (b.set 9 (.inr (8*q))).set 12 (.inl (i+1))
  have move := exec_mul (w := w) (dst := 9) (s := b) (a := 7) (b := 10) (x := (8 : ℚ))
    (y := q) h.eight v
  have bump := exec_wordAdd (w := w) (dst := 12) (x := b.set 9 (.inr (8*q))) (a := 12)
    (b := 1) (u := i) (v := 1) h.count h.data.one (by omega)
  have data : DataAt c w p d := by
    refine ⟨h.data.one,h.data.len,h.data.src,h.data.zero,h.data.divisor,h.data.mat.fit,?_⟩
    intro j
    exact (Function.update_of_ne (show p+j.val ≠ r+i by omega) _ _).trans (h.data.mat.cell j)
  obtain ⟨e,run,next,f⟩ := search_spec (lo := 8*q) data rfl
  refine ⟨e,put.within.seq (move.within.seq (bump.within.seq run)),data.keep f,
    (f.reg 5 (by decide)).trans h.dst,(f.reg 7 (by decide)).trans h.eight,
    f.reg 12 (by decide),hi,?_,?_,8*q,Or.inr ⟨u,rfl,rfl⟩,next⟩
  · intro j hj
    rw [f.mem_eq]
    by_cases e : j = u
    · subst j
      exact Function.update_self ..
    · have ne : j.val ≠ i := fun eq => e (Fin.ext eq)
      exact (Function.update_of_ne (show r+j.val ≠ r+i by omega) _ _).trans (h.sent j (by omega))
  · intro j hj
    rw [f.mem_eq]
    exact (Function.update_of_ne (show j ≠ r+i by omega) _ _).trans (h.other j (by omega))

def loop : Block := .loop (.test .lt ![6,10]) emit

def rate (n : ℕ) := 2+(1+(1+searchCost n))+2

theorem loop_spec (h : Progress s a w p r d i)
    (sep : p+n*n ≤ r) (fit : r+(rationalScales d).card < 2^w) :
    ∃ b, ExecWithin w loop a b (((rationalScales d).card-i)*rate n+2) ∧
      Progress s b w p r d (rationalScales d).card := by
  induction delta : (rationalScales d).card-i generalizing i a with
  | zero =>
    have := h.le
    obtain rfl : i = (rationalScales d).card := by omega
    rw [zero_mul,Nat.zero_add]
    exact ⟨_,(show Exec w loop a a 2 from .loop_exit
      ((lt_eval w h.data.zero h.stop).trans (by simp))).within,h⟩
  | succ j ih =>
    have hi : i < (rationalScales d).card := by omega
    obtain ⟨b,run,g⟩ := emit_spec h hi sep fit
    obtain ⟨e,tail,done⟩ := ih g (by omega)
    have guard := (lt_eval w h.data.zero (h.more hi)).trans
      (show _ = some true by simp [rank_pos])
    rw [Nat.succ_mul,show j*rate n+rate n+2 = 2+(1+(1+searchCost n))+(j*rate n+2)+2 by
      unfold rate; omega]
    exact ⟨_,.loop_iter guard run tail,done⟩

end SC.Radii

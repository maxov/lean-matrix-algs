import Applications.Cut.Nonuniform.Score.Pair

/-! Both crossing sums in one read-only scan. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}

def countStep : Block := .seq pair (.op (.alu .wordAdd 10 ![10,1]))
def countStart : Block :=
  .seq (.op (.const 10 (.word 0))) <| .seq (.op (.const 14 (.rational 0)))
    (.op (.const 15 (.rational 0)))
def count : Block := .seq countStart (.loop (belowLength 10 7) countStep)

theorem Weights.keep {R : Set (Fin 28)} (h : Weights s w p q C D) (a : Frame R ∅ s d)
    (spare : ∀ i, i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7 → i ∉ R) :
    Weights d w p q C D :=
  ⟨(a.reg 1 (spare _ (by decide))).trans h.one,(a.reg 2 (spare _ (by decide))).trans h.size,
    (a.reg 5 (spare _ (by decide))).trans h.cap,(a.reg 6 (spare _ (by decide))).trans h.dem,
    (a.reg 7 (spare _ (by decide))).trans h.len,h.cs.keep a.mem_eq,h.ds.keep a.mem_eq⟩

theorem Row.keep {R : Set (Fin 28)} (h : Row s w p q r C D f) (a : Frame R ∅ s d)
    (spare : ∀ i : Fin 28, i ≤ 7 → i ∉ R) : Row d w p q r C D f :=
  ⟨h.toWeights.keep a (fun i hi => spare i (by rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide)),
    (a.reg 4 (spare _ (by decide))).trans h.ptr,h.data.keep a.mem_eq⟩

theorem count_spec (h : Row s w p q r C D f) (th : s.regs 13 = .inr t) :
    ∃ d, ExecWithin w count s d (3+(n*n*(16+2)+2)) ∧
      d.regs 14 = .inr (rationalCutCost C (rationalAbove f t)) ∧
      d.regs 15 = .inr (rationalCutCost D (rationalAbove f t)) := by
  have A := h.cs.fit
  have fit : n*n < 2^w := by omega
  let I (i : ℕ) (d : State) := Row d w p q r C D f ∧ d.regs 13 = .inr t ∧
    d.regs 10 = .inl i ∧ d.regs 14 = .inr (partialCost C f t i) ∧
    d.regs 15 = .inr (partialCost D f t i)
  let u := ((s.set 10 (.inl 0)).set 14 (.inr 0)).set 15 (.inr 0)
  have start : Exec w countStart s u 3 :=
    thenDo 2 (exec_word (by omega : 0 < 2^w)) (exec_zero.seq exec_zero)
  have init : I 0 u :=
    ⟨h.keep (Frame.scratch start.within {10,14,15} (by decide)) (by decide),
      th,rfl,by simp [partialCost,u,Data.set],by simp [partialCost,u,Data.set]⟩
  have step (i : ℕ) (d : State) (inv : I i d) (hi : i < n*n) :
      ∃ v, ExecWithin w countStep d v 16 ∧ I (i+1) v := by
    obtain ⟨row,ht,idx,c,e⟩ := inv
    let j : Fin (n*n) := ⟨i,hi⟩
    obtain ⟨a,run,hc,he⟩ := pair_spec j row idx ht c e
    have keep := Frame.scratch run {11,12,14,15,19} (by decide)
    have bump := exec_wordAdd (dst := 10) ((keep.reg 10 (by decide)).trans idx)
      ((keep.reg 1 (by decide)).trans row.one) (show i+1 < 2^w by omega)
    have whole : ExecWithin w countStep d (a.set 10 (.inl (i+1))) 16 := run.seq bump.within
    have safe := Frame.scratch whole {10,11,12,14,15,19} (by decide)
    refine ⟨_,whole,row.keep safe (by decide),(safe.reg 13 (by decide)).trans ht,rfl,?_,?_⟩
    · rw [partial_step (C := C) (f := f) (t := t) j]
      exact hc
    · rw [partial_step (C := D) (f := f) (t := t) j]
      exact he
  obtain ⟨v,run,_,_,_,c,e⟩ := scan 10 7 fit I (fun _ _ a => ⟨a.2.2.1,a.1.len⟩) init step
  rw [partial_end] at c e
  exact ⟨v,start.within.seq run,c,e⟩

end SC.Scores

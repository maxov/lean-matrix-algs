import NonuniformCut.ScorePair
import RAMLib.Algebraic.Tabulate

/-! In-place rational array kernels reserve registers below 15 for
parameters. The index and result live in 15 and 18. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q ArrayAt Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def slots (len dst : Fin 28) : Tabulate 28 :=
  ⟨15,len,1,dst,18,19,by decide,by decide⟩

def Low (s a : Scores.State) := ∀ r : Fin 28, r < 15 → a.regs r = s.regs r

def Outside (s a : Scores.State) (p n : ℕ) :=
  ∀ i, i < p ∨ p+n ≤ i → a.mem i = s.mem i

theorem Outside.array {f : Fin m → ℚ} (h : Outside s a p n) (d : ArrayAt s w j f)
    (disj : j+m ≤ p ∨ p+n ≤ j) : ArrayAt a w j f :=
  ⟨d.fit,fun i => (h _ (by omega)).trans (d.cell i)⟩

theorem table_spec {len dst : Fin 28} {element : Block}
    (fixed : len < 15 ∧ dst < 15) (one : s.regs 1 = .inl 1)
    (count : s.regs len = .inl n) (ptr : s.regs dst = .inl p)
    (room : p+n < 2^w) (pure : readOnly element)
    (eval : ∀ (u : Fin n) a, Low s a → a.regs 15 = .inl u.val → Outside s a p u.val →
      ∃ b, Exec w element a b t ∧ b.regs 18 = .inr (v u) ∧
        Frame {18,19,20,21,22,23,24,25,26,27} ∅ a b) :
    ∃ a, Exec w ((slots len dst).program element) s a (1+(n*(t+3+2)+2)) ∧
      Low s a ∧ Outside s a p n ∧ ArrayAt a w p v := by
  obtain ⟨a,run,_,out,keep,rest⟩ := (slots len dst).spec (fun i => i < 15)
    (z := fun i => .inr (v i)) (fun i hi => by change i ≠ 15 ∧ i ≠ 19; omega)
    ⟨by change (1 : Fin 28) < 15; decide,fixed⟩ (fun _ => rfl) one count ptr (by omega) room.le pure (b := t)
    (by
      intro u d h
      obtain ⟨e,run,val,f⟩ := eval u d h.keep h.idx h.rest
      exact ⟨e,run,val,(f.reg 15 (by decide)).trans h.idx,
        fun i hi => f.reg i (by simp; omega),f.mem_eq⟩)
  exact ⟨a,run,keep,rest,room,out⟩

end SC.GramRAM

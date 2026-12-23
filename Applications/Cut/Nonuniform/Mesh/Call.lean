import Applications.Cut.Nonuniform.Mesh.Header

/-! Reuse the projection and the distance matrix across vertex and
scale calls. Only the two working rows are overwritten. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def evaluate : Block := .seq setup (.seq build Compressed.evaluate)

def evalCost (d : Fin n → Fin n → ℚ) (r : ℚ) (x : Fin n) :=
  setupCost d r+(buildCost d r x+Compressed.cost n)

theorem evaluate_spec (h : Layout s w d v r x) :
    ∃ a, ExecWithin w evaluate s a (evalCost d r x) ∧ a.regs 0 = .inl 0 ∧
      a.regs 9 = .inr (fastScore d r (mesh d r) v x) ∧
      ∀ j, j < keys n ∨ inner n+n ≤ j → a.mem j = s.mem j := by
  obtain ⟨b,prepare,live⟩ := setup_spec h
  have start := Frame.scratch prepare {6,14,15,16,17,18,20,21,22,23,24,25,26} (by decide)
  obtain ⟨c,make,zero,data,away⟩ := build_spec live
  obtain ⟨e,run,out⟩ := Compressed.evaluate_spec data
  unfold positions means at out
  rw [Compressed.fast] at out
  have fr := Frame.scratch run {3,9,10,11,12,13,14,15,16,17} (by decide)
  exact ⟨_,prepare.seq (make.seq run),(fr.reg 0 (by decide)).trans zero,out,
    fun j hj => by rw [fr.mem_eq,away j hj,start.mem_eq]⟩

def call : Block := .seq layout evaluate

theorem call_spec (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (dim : s.regs 2 = .inl n) (index : s.regs 11 = .inl x.val) (radius : s.regs 12 = .inr r)
    (vec : ArrayAt s w 3 v) (mat : ArrayAt s w (table n) (flat (Matrix.of d)))
    (fit : inner n+n < 2^w) :
    ∃ a, ExecWithin w call s a (12+evalCost d r x) ∧
      a.regs 9 = .inr (fastScore d r (mesh d r) v x) ∧
      ∀ j, j < keys n ∨ inner n+n ≤ j → a.mem j = s.mem j := by
  obtain ⟨b,start,h⟩ := layout_spec zero one dim index radius vec mat fit
  have f := Frame.scratch start.within {4,5,7,8,9,10,11,13,27} (by decide)
  obtain ⟨c,run,_,out,away⟩ := evaluate_spec h
  exact ⟨_,start.within.seq run,out,fun j hj => (away j hj).trans (congrFun f.mem_eq j)⟩

end SC.MeshRAM

import Applications.Cut.Nonuniform.Batch.Copy

/-! Validate the length and Boolean words explicitly. No data about
the solver matrix beyond its original header is needed to start. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

theorem vector_valid {m : ℕ} (f : Fin m → ℚ) (fit : m < 2^w) :
    ∀ v ∈ Rational.vector.encode (List.ofFn f), admissible w v = true := by
  rw [Rational.vector,vectorCells]
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact decide_eq_true fit
  · obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hv
    rfl

theorem valid (h : Fits w a) : Valid w a := by
  have le := h.pre
  have eq := count_eq a
  have fit : a.n*a.n < 2^w := by omega
  intro v hv
  rw [payload_cells,List.mem_cons,List.mem_append,List.mem_append] at hv
  rcases hv with rfl|l|r|bits
  · exact decide_eq_true h.small
  · exact vector_valid _ fit _ l
  · exact vector_valid _ fit _ r
  · rw [tape_cells,List.mem_cons,List.mem_map] at bits
    rcases bits with rfl|⟨b,_,rfl⟩
    · exact decide_eq_true (by omega : a.tape.length < 2^w)
    · exact decide_eq_true (lt_of_le_of_lt (show b.toNat ≤ 1 by cases b <;> decide) (by omega : 1 < 2^w))

def start : Prog := .seq (lift GramRAM.init) (.seq (lift GramRAM.allocate) protect)

def initCost (a : Input) := 9+(12+copyCost a)

theorem start_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (encoding.encode a)) (h : Fits w a) :
    ∃ b, Exec w start s b (initCost a) ∧ Locations b a ∧ Prepared b w a ∧
      OutputsSlice b.mem (destination a) (cells a) := by
  rw [encode] at input
  obtain ⟨head,rest⟩ := splitCells input
  rw [head_length,Nat.zero_add] at rest
  obtain ⟨b,init,g,d,j,bits⟩ := GramRAM.init_spec (s := view s) a.toInput zero head h.top
  obtain ⟨c,alloc,ptr,f⟩ := GramRAM.allocate_spec g bits h.top
  have l := Registers.exec bank init
  let x := Registers.merge bank s b
  have ex : Exec w (lift GramRAM.allocate) x (Registers.merge bank x c) 12 :=
    Registers.exec bank (by rw [show Registers.view bank x = b from Registers.view_merge ..]; exact alloc)
  let y := Registers.merge bank x c
  have prep : Prepared y w a := by
    have v : view y = c := Registers.view_merge ..
    refine ⟨by rw [v]; exact GramRAM.frozen alloc.within (by decide) g,
      by rw [v]; exact d.keep f.mem_eq,(Registers.read bank x c 8).trans ptr,
      (Registers.read bank x c 9).trans ((f.reg 9 (by decide)).trans j)⟩
  have fr := Frame.scratch init.within {1,2,3,4,5,6,7,9,10} (by decide)
  have mem : y.mem = s.mem := f.mem_eq.trans fr.mem_eq
  obtain ⟨e,run,post⟩ := protect_spec prep h (valid h) (by rw [mem]; exact rest)
  exact ⟨_,l.seq (ex.seq run),post⟩

end SC.BatchRAM

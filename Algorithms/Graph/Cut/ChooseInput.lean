import Algorithms.Graph.Cut.ChooseScore

/-! The first candidate starts immediately after the edge triples.
Keep a full tagged copy while reusing the evaluator on the fallback. -/
namespace GraphAlgorithms.Cut
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {S F : Finset (Fin n)}

abbrev first (m : ℕ) := m*3+1
abbrev second (n m : ℕ) := first m+(n+1)
abbrev saved (n m : ℕ) := second n m+(n+1)
abbrev SideData (S : Finset (Fin n)) := vectorEnc.encode (List.ofFn (indicator S))

structure Positions (n m : ℕ) (x : ℝ) (s : D) : Prop extends Bounds s (n+1) where
  prev : s.regs 12 = .inr x
  left : s.regs 13 = .inl (first m)
  right : s.regs 14 = .inl (second n m)
  out : s.regs 16 = .inl (saved n m)
  dest : s.regs 4 = .inl (saved n m)

def positions : Block :=
  .seq (.op (.copy 12 4)) <| .seq (.op (.alu .wordSub 13 ![6,3])) <|
  .seq (.op (.alu .wordAdd 2 ![1,3])) <| .seq (.op (.copy 1 3)) <|
  .seq (.op (.alu .wordAdd 14 ![13,2])) <| .seq (.op (.alu .wordAdd 16 ![14,2]))
    (.op (.copy 4 16))

theorem positions_spec {x : ℝ} (val : s.regs 4 = .inr x) (dim : s.regs 1 = .inl n)
    (one : s.regs 3 = .inl 1) (base : s.regs 6 = .inl (m*3+2)) (fit : saved n m+n < 2^w) :
    ∃ t, Exec w positions s t 7 ∧ Positions n m x t ∧ t.mem = s.mem := by
  have copy : Exec w (.op (.copy 12 4)) s (s.set 12 (.inr x)) 1 := by
    apply Cslib.Program.Exec.op
    change (Op.copy (M := real) 12 4).eval w s = _
    simp [Op.eval,real,model,admissible,Data.move,val]
  have sf : saved n m < 2^w := by omega
  unfold saved second first at fit
  unfold positions
  refine ⟨_,thenDo 6 copy <| thenDo 5 (exec_wordSub (i := m*3+2) (j := 1)
      (by exact base) (by exact one) (by omega) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := n) (v := 1) (by exact dim) (by exact one) (by omega)) <|
    thenDo 3 (exec_copy (n := 1) (by exact one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := first m) (v := n+1) rfl rfl (by unfold first; omega)) <|
    thenDo 1 (exec_wordAdd (u := second n m) (v := n+1) rfl rfl sf)
      (exec_copy (n := saved n m) rfl sf),⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

abbrev edges (G : Graph n m) :=
  (encList EnergyInput.triple).encode (membership G ∅).edges

theorem edge_length : (edges G).length = first m := (membership G ∅).extent

theorem sideFits (S : Finset (Fin n)) (fit : n < 2^w) :
    ∀ v ∈ SideData S, admissible w v = true := by
  unfold SideData
  rw [vector_cells]
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact decide_eq_true fit
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    rfl

def relocate : Block := .seq (Kernel.copy 13) <| .seq (.op (.copy 4 13)) (Kernel.copy 14)

theorem relocate_spec (h : Positions n m (expansion G S) s)
    (input : OutputsSlice s.mem 0 (membership G S).cells)
    (fallback : OutputsSlice s.mem (second n m) (SideData F))
    (fit : saved n m+n < 2^w) :
    ∃ t, Exec w relocate s t (14*n+21) ∧ OutputsSlice t.mem 0 (membership G F).cells ∧
      OutputsSlice t.mem (saved n m) (SideData S) ∧ t.regs 12 = .inr (expansion G S) ∧
      t.regs 13 = .inl (first m) ∧ t.regs 16 = .inl (saved n m) := by
  obtain ⟨g,a⟩ := MatrixAlgorithms.split (l := edges G) (r := SideData S) input
  rw [edge_length,zero_add] at a
  have sep : second n m = first m+(n+1) := rfl
  have stop : saved n m = second n m+(n+1) := rfl
  obtain ⟨d,run,stored,k,rest⟩ := copySlice h.toBounds h.dest h.left (by decide)
    (by omega : n+1 < 2^w) (by omega) (by omega) (.inl (by omega))
    (vector_length _) a (sideFits _ (by omega))
  have move := exec_copy (dst := 4) ((k 13 (by decide)).trans h.left) (by omega : first m < 2^w)
  let e := d.set 4 (.inl (first m))
  have hdr : Bounds e (n+1) := ⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩
  have f : OutputsSlice e.mem (second n m) (SideData F) :=
    keepSlice fallback (t := d) (fun i hi => rest _ (.inl (by
      unfold SideData at hi; rw [vector_length] at hi; omega)))
  obtain ⟨t,cp,out,l,frame⟩ := copySlice (s := e) (p := first m) (src := 14) hdr rfl
    ((k 14 (by decide)).trans h.right) (by decide) (by omega : n+1 < 2^w) (by omega) (by omega)
    (.inr (by omega)) (vector_length _) f (sideFits _ (by omega))
  have keep (i : Reg) (hi : Protected i) (ne : i ≠ 4) : t.regs i = s.regs i := by
    rw [l i hi,show e.regs i = d.regs i by simp [e,Data.set,ne],k i hi]
  rw [show 14*n+21 = 1+((n+1)*7+2)+(1+(1+((n+1)*7+2))) by omega]
  refine ⟨_,run.seq (move.seq cp),?_,keepSlice stored (fun j _ => frame _ (.inr (by omega))),
    (keep 12 (by decide) (by decide)).trans h.prev,(keep 13 (by decide) (by decide)).trans h.left,
    (keep 16 (by decide) (by decide)).trans h.out⟩
  apply joinSlices (l := edges G) (r := SideData F)
  · apply keepSlice g
    intro i hi
    rw [edge_length] at hi
    exact (frame _ (.inl (by omega))).trans (rest _ (.inl (by omega)))
  · rwa [edge_length,zero_add]

end
end GraphAlgorithms.Cut

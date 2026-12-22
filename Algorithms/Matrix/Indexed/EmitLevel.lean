import Algorithms.Matrix.Indexed.LevelRows
import Algorithms.Machine.Algebraic.Vector

/-! Write a row of shifted word indices and its trailing zero. The same
writer installs a blank row by emitting a constant in every column. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Levels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n b p q c : ℕ} {s : D} {x : Fin n → Fin n}

def emit (element : Block) : Block :=
  .seq (update element) (.seq (storeAt 0 10 4 2)
    (.seq (.op (.alu .wordAdd 4 ![4,2])) (.op (.alu .wordAdd 4 ![4,1]))))

def Saved (s t : D) := ∀ i, Protected i → i ≠ 4 → t.regs i = s.regs i

theorem emit_spec {element : Block} {z : Fin n → ℕ ⊕ ℝ}
    (h : Bounds s n) (zero : s.regs 0 = .inl 0) (dst : s.regs 4 = .inl p)
    (room : p+n+1 < 2^w) (valid : ∀ j, admissible w (z j) = true)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, Prefix s p z j.val d →
      ∃ e, Exec w element d e c ∧ e.regs 8 = z j ∧ e.regs 3 = .inl j.val ∧
        Keep d e ∧ e.mem = d.mem) :
    ∃ t, Exec w (emit element) s t (n*(c+5)+7) ∧ t.regs 4 = .inl (p+n+1) ∧
      OutputsSlice t.mem p (List.ofFn z ++ [.inl 0]) ∧ Saved s t ∧ Outside s t p (n+1) := by
  obtain ⟨d,run,_,out,k,rest⟩ := updateCells_spec valid h dst (by omega) (by omega) pure eval
  have d4 := (k 4 (by decide)).trans dst
  have d2 := (k 2 (by decide)).trans h.len
  have endRow := exec_storeWordAt (tmp := 10) d4 d2 (by omega : p+n < 2^w)
    (by decide : (0 : Reg) ≠ 10) ((k 0 (by decide)).trans zero) (Nat.two_pow_pos _)
  let f := (d.set 10 (.inl (p+n))).write (p+n) (.inl 0)
  have move := exec_wordAdd (x := f) (dst := 4) (a := 4) (b := 2) (u := p) (v := n)
    d4 d2 (by omega : p+n < 2^w)
  have next := exec_wordAdd (x := f.set 4 (.inl (p+n))) (dst := 4) (a := 4) (b := 1)
    rfl ((k 1 (by decide)).trans h.one) room
  rw [show n*(c+5)+7 = 1+(n*(c+3+2)+2)+(2+(1+1)) by ring]
  refine ⟨_,run.seq (endRow.seq (move.seq next)),rfl,joinSlices ?_ ?_,?_,?_⟩
  · intro j hj
    rw [List.getElem_ofFn]
    exact (Function.update_of_ne (by simp at hj; omega : p+j ≠ p+n) _ _).trans
      (out ⟨j,by simpa using hj⟩)
  · rw [List.length_ofFn,outputsSlice_cons]
    exact ⟨Function.update_self ..,fun _ lt => by simp at lt⟩
  · intro i hi ne
    have := (protected_ne hi).2.2.2.1
    simp [f,Data.set,Data.write,ne,this,k _ hi]
  intro j hj
  exact (Function.update_of_ne (by omega : j ≠ p+n) _ _).trans (rest j (by omega))

def writeShift := emit (.seq (loadAt 8 10 5 3) (.op (.alu .wordAdd 8 ![8,6])))

theorem writeShift_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0) (dst : s.regs 4 = .inl p)
    (room : p+n+1 < 2^w) (src : s.regs 5 = .inl q) (offset : s.regs 6 = .inl b)
    (before : q+n ≤ p) (small : b+n ≤ 2^w) (data : OutputsSlice s.mem q (words x)) :
    ∃ t, Exec w writeShift s t (n*8+7) ∧ t.regs 4 = .inl (p+n+1) ∧
      OutputsSlice t.mem p (shift b x) ∧ Saved s t ∧ Outside s t p (n+1) := by
  apply emit_spec (c := 3) (z := fun i => .inl ((x i).val+b)) h zero dst room
    (fun i => decide_eq_true (by omega : (x i).val+b < 2^w)) rfl
  intro i d hd
  have cell : d.mem (q+i.val) = .inl (x i).val := by
    rw [hd.rest _ (by omega)]
    simpa [words] using data i.val (by simp [words])
  have read := exec_loadWordAt (dst := 8) (tmp := 10) ((hd.keep 5 (by decide)).trans src)
    hd.idx (by omega : q+i.val < 2^w) (by omega : (x i).val < 2^w) cell
  let e := (d.set 10 (.inl (q+i.val))).set 8 (.inl (x i).val)
  have add := exec_wordAdd (x := e) (dst := 8) (a := 8) (b := 6) rfl
    ((hd.keep 6 (by decide)).trans offset) (by omega : (x i).val+b < 2^w)
  refine ⟨_,read.seq add,rfl,hd.idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,h8,_,h10,_⟩ := protected_ne hj
  simp [e,Data.set,h8,h10]

def writeBlank := emit (.op (.copy 8 14))

theorem writeBlank_spec {k : ℕ} (h : Bounds s n) (zero : s.regs 0 = .inl 0) (dst : s.regs 4 = .inl p)
    (room : p+n+1 < 2^w) (val : s.regs 14 = .inl (k*n+1)) (fit : k*n+1 < 2^w) :
    ∃ t, Exec w writeBlank s t (n*6+7) ∧ t.regs 4 = .inl (p+n+1) ∧
      OutputsSlice t.mem p (blank n k) ∧ Saved s t ∧ Outside s t p (n+1) := by
  rw [blank,← List.ofFn_const]
  apply emit_spec (n := n) (c := 1) (z := fun _ => .inl (k*n+1))
    h zero dst room (fun _ => decide_eq_true fit) rfl
  intro i d hd
  exact ⟨_,exec_copy (dst := 8) ((hd.keep 14 (by decide)).trans val) fit,rfl,hd.idx,
    fun j hj => Function.update_of_ne (protected_ne hj).2.1 _ _,rfl⟩

end MatrixAlgorithms.Indexed.Levels

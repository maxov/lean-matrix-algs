import Algorithms.Machine.Record.Template
import Algorithms.Machine.RAM.AccessFrame
import Algorithms.Matrix.Indexed.GroupLabels
import Algorithms.Matrix.Indexed.Identity

/-! Restrict a partition to selected indices. Each extra index forms
its own singleton. No pass over the unselected keys is needed. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Levels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel RAMLib.Sequence
variable {m n p q r a h w : ℕ} {s : D} {sel : Fin m → Fin n} {x : Fin n → Fin n}

def singletons (m h : ℕ) : Cells := List.ofFn (fun i : Fin h => .inl (m+i.val))

def extra : Record.Template Unit 24 :=
  ⟨4,1,8,9,fun _ => 2,by decide,fun _ => by decide⟩

def entries (h : ℕ) : List (Record.Entry Unit) :=
  List.ofFn fun i : Fin h => .word i.val [()]

def extend (h : ℕ) : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,2])) (extra.write (entries h))

theorem extend_spec (head : Bounds s m) (ptr : s.regs 4 = .inl p) (fit : p+m+h < 2^w) :
    ∃ t, ExecWithin w (extend h) s t (1+h*4) ∧
      OutputsSlice t.mem (p+m) (singletons m h) ∧ t.regs 4 = .inl (p+m+h) ∧
      (∀ i, Protected i → i ≠ 4 → t.regs i = s.regs i) ∧ Outside s t (p+m) h := by
  have move := exec_wordAdd (dst := 4) ptr head.len (show p+m < 2^w by omega)
  have eq : (entries h).map (Record.Entry.value ℝ (fun _ => m)) = singletons m h := by
    rw [entries,List.map_ofFn,singletons]
    simp [Function.comp_def,Record.Entry.value,add_comm]
  have len : (entries h).length = h := List.length_ofFn
  obtain ⟨t,go,keep,last,data,mem⟩ := Record.Template.write_spec
    (s := s.set 4 (.inl (p+m))) (u := extra) (v := fun _ => m) (p := p+m) (b := 4)
    (entries h) rfl head.one (fun _ => head.len) (fun _ => by omega : ∀ _ : Unit, m < 2^w)
    (by
      rw [eq]
      intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact decide_eq_true (by omega : m+i.val < 2^w))
    (by intro e he; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he; exact le_rfl)
    (by rwa [len])
  rw [len] at go last mem
  rw [eq] at data
  refine ⟨t,move.within.seq go,data,last,?_,mem⟩
  intro i hi ne
  obtain ⟨_,h8,h9,_⟩ := protected_ne hi
  exact (keep i (by simp [extra,ne,h8,h9])).trans (Function.update_of_ne ne _ _)

def restrictLevel (h : ℕ) : Block := .seq groupLabels (extend h)

def restricted (sel : Fin m → Fin n) (h : ℕ) (x : Fin n → Fin n) :=
  words (lastMatch (x ∘ sel)) ++ singletons m h

theorem restrictLevel_spec (head : Bounds s m) (dest : s.regs 4 = .inl p)
    (indices : s.regs 5 = .inl q) (keys : s.regs 6 = .inl r) (table : s.regs 7 = .inl a)
    (room : a+n < 2^w) (dst : p+m+h ≤ a) (lo : q+m ≤ p) (hi : a+n ≤ r)
    (keyFit : r+n < 2^w) (xs : Indices s q sel) (ys : OutputsSlice s.mem r (words x)) :
    ∃ t, ExecWithin w (restrictLevel h) s t (m*20+h*4+7) ∧
      OutputsSlice t.mem p (restricted sel h x) ∧ t.regs 4 = .inl (p+m+h) ∧
      (∀ i, Protected i → i ≠ 4 → t.regs i = s.regs i) ∧
      ∀ j, j < p ∨ p+m+h ≤ j → j < a ∨ a+n ≤ j → t.mem j = s.mem j := by
  obtain ⟨d,go,writes,row,keep,_⟩ := groupLabels_spec head dest indices keys table room
    (by omega) (.inl lo) (.inr hi) (by omega) keyFit xs (words_at.mp ys)
  have b : Bounds d m :=
    ⟨(keep 1 (by decide)).trans head.one,(keep 2 (by decide)).trans head.len⟩
  obtain ⟨t,last,out,cur,regs,fr⟩ := extend_spec (h := h) b ((keep 4 (by decide)).trans dest)
    (by omega : p+m+h < 2^w)
  have len : (words (lastMatch (x ∘ sel))).length = m := List.length_ofFn
  refine ⟨t,(go.seq last).mono (by omega),joinSlices (Record.keepSlice (words_at.mpr row)
    (fun j _ hj => fr j (.inl (by omega)))) (by rwa [len]),cur,
    fun i hi ne => (regs i hi ne).trans (keep i hi),?_⟩
  intro j hj hj'
  refine (fr j (by omega)).trans ((WritesIn.frame writes go).mem j ?_)
  rintro (⟨i,rfl⟩ | ⟨low,high⟩)
  · unfold labelAddress at hj'
    omega
  change p ≤ j at low
  change j < p+m at high
  omega

end MatrixAlgorithms.Indexed.Levels

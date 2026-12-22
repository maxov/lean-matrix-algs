import Algorithms.Machine.Record.VariableFold
import Algorithms.Matrix.Indexed.MarkLevel

/-! Fold all levels from a single packed input and return the updated flags in place. -/
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {m n p q r w h : ℕ} {s t : D} {index : Fin m → Fin n} {cap total : Vec n}
    {flags weights : Vec m} {K : ℝ}

variable {ls : List (Level m)}

def boot : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.load 16 1)) <| .seq (.op (.const 4 (.word 2))) <|
  .seq (.op (.load 12 4)) <| .seq (.op (.store 4 2)) <|
  .seq (.op (.copy 18 4)) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 6 ![4,2])) <| .seq (.op (.alu .wordAdd 7 ![6,2]))
    (.op (.const 17 (.rational 1)))

def limit (ls : List (Level m)) := 3+m+m+(ls.flatMap Level.cells).length

def input (weights flags : Vec m) (K : ℝ) (ls : List (Level m)) : Cells :=
  .inl m :: .inr K :: .inl (limit ls) ::
    (fields flags ++ (fields weights ++ ls.flatMap Level.cells))

theorem boot_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (input weights flags K ls)) (fit : limit ls+m < 2^w) :
    ∃ t, Exec w boot s t 11 ∧ Context w (limit ls) (3+m+m) weights flags K t ∧
      OutputsSlice t.mem (3+m+m) (ls.flatMap Level.cells) := by
  simp only [input,outputsSlice_cons] at stored
  obtain ⟨len,scale,stop,body⟩ := stored
  obtain ⟨prev,body⟩ := splitCells body
  obtain ⟨values,src⟩ := splitCells body
  have eq (u : Vec m) : (fields u).length = m := List.length_ofFn
  rw [eq] at values
  rw [eq,eq] at src
  have lo : 3+m+m ≤ limit ls := Nat.le_add_right ..
  have run : Exec w boot s _ 11 :=
    thenDo 10 (exec_read zero len (by omega) (decide_eq_true (show m < 2^w by omega))) <|
    thenDo 9 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 8 (exec_read (a := 1) (v := .inr K) rfl scale (by omega) rfl) <|
    thenDo 7 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 6 (exec_read (a := 2) (v := .inl (limit ls)) rfl stop (by omega)
      (decide_eq_true (show limit ls < 2^w by omega))) <|
    thenDo 5 (Exec.store (M := real) (a := 2) (by simp [model,address,Data.set,show 2 < 2^w by omega])
      (by exact decide_eq_true (show m < 2^w by omega))) <|
    thenDo 4 (exec_copy (n := 2) rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := 2) (v := 1) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := 3) (v := m) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := 3+m) (v := m) rfl rfl (by omega)) exec_one
  refine ⟨_,run,⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,le_rfl,fit⟩,?_⟩
  · simp [Data.set,Data.write]
  · intro i
    simpa [Data.set,Data.write,show 3+i.val ≠ 2 by omega] using holds_fields prev i
  · intro i
    simpa [Data.set,Data.write,show 3+m+i.val ≠ 2 by omega] using holds_fields values i
  apply Record.keepSlice src
  intro j lo _
  simp [Data.set,Data.write,show j ≠ 2 by omega]

def scan : Block := .seq boot (.loop (belowLength 7 12) advance)

def time (ls : List (Level m)) := (ls.map (fun l => 17+27*m+4*l.n+2)).sum+14

theorem scan_program (wide : 8 ≤ w) (fit : limit ls+m < 2^w)
    (weights flags : Vec m) (K : ℝ) :
    ExecutesSlice w (scan.program 18) (.initList (.inl 0) (input weights flags K ls))
      (vectorEnc.encode (List.ofFn (ls.foldl (Level.apply weights K) flags))) (time ls) := by
  obtain ⟨d,start,a,src⟩ := boot_spec rfl (initial_slice (input weights flags K ls)) fit
  obtain ⟨t,run,out⟩ := Record.fold_spec (ptr := 7) (stop := 12) (body := advance)
    (Level.apply weights K) (fun l => 17+27*m+4*l.n)
    (fun i z => Context w (limit ls) i weights z K)
    (fun l => by simp) (fun _ _ _ u => ⟨u.cur,u.stop⟩)
    (by
      intro l i z e u data le
      obtain ⟨v,pass,next,rest⟩ := advance_spec u data le
      exact ⟨v,pass,next,fun j lo hi => rest j (by omega) hi⟩)
    (by omega : limit ls < 2^w) rfl a src
  have lo : 3+m+m ≤ limit ls := Nat.le_add_right ..
  have full := (vector_result out.ret (by omega : 2+m < 2^w) out.len out.data).halt
    (start.seq run) (lt_of_lt_of_le (by decide : scan.size < 2^8)
      (Nat.pow_le_pow_right (by decide) wide))
  unfold time
  convert full using 1 <;> first | rfl | omega

theorem time_le (ls : List (Level m)) (pos : 0 < m) :
    time ls ≤ ls.length*(50*m)+14 := by
  unfold time
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ls.length]
    have := l.bound
    omega

theorem limit_le (ls : List (Level m)) :
    limit ls+m ≤ 3+3*m+ls.length*(2*m+1) := by
  unfold limit
  induction ls with
  | nil => simp; omega
  | cons l ls ih =>
    simp only [List.flatMap_cons,List.length_append,Level.length,List.length_cons,Nat.succ_mul ls.length]
    have := l.bound
    omega

end
end MatrixAlgorithms.Indexed.Mark

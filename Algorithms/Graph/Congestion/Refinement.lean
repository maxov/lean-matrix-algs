import Algorithms.Matrix.Indexed.Identity
import Algorithms.Machine.Algebraic.Checked
import Algorithms.Machine.RAM.Counted
import Algorithms.Graph.Congestion.Theory.Representatives
import Algorithms.Machine.Record.ScanRight
import Algorithms.Matrix.Indexed.GroupPairs

/-! Compute every suffix refinement in place. Adjacent label arrays
are grouped from right to left, using one shared table above the arrays. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
variable {V : Type} {n w p a m : ℕ} {s : D} (e : V ≃ Fin n)

def row (P : V → V) : Cells := Indexed.Levels.words (labels e P)

theorem row_length (P : V → V) : (row e P).length = n := List.length_ofFn

theorem row_at {P : V → V} :
    OutputsSlice s.mem p (row e P) ↔ Indices s p (labels e P) := Indexed.Levels.words_at

theorem row_valid (P : V → V) (fit : n < 2^w) : Record.Valid w (row e P) :=
  Indexed.Levels.words_valid (labels e P) fit

structure Head (n a w m p : ℕ) (s : D) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  here : s.regs 6 = .inl p
  table : s.regs 7 = .inl a
  left : s.regs 12 = .inl m
  fit : m < 2^w

def step : Block :=
  .seq (.op (.alu .wordSub 4 ![6,2])) <| .seq (.op (.copy 5 4)) <|
  .seq groupPairs <| .seq (.op (.copy 6 4)) (.op (.alu .wordSub 12 ![12,1]))

theorem step_frame (fit : n < 2^w) (room : a+n*n < 2^w) (P Q : V → V)
    (h : Head n a w (m+1) (p+n) s) (space : p+n+n ≤ a)
    (x : OutputsSlice s.mem p (row e P)) (y : OutputsSlice s.mem (p+n) (row e Q)) :
    ∃ t, ExecWithin w step s t (n*24+10) ∧ Head n a w m p t ∧
      OutputsSlice t.mem p (row e (refineLabels e P Q)) ∧
      ∀ j, j < a ∨ a+n*n ≤ j → j < p ∨ p+n ≤ j → t.mem j = s.mem j := by
  have prev := exec_wordSub (dst := 4) h.here h.len (by omega : p+n < 2^w) (by omega)
  rw [Nat.add_sub_cancel] at prev
  let d := s.set 4 (.inl p)
  have copy := exec_copy (s := d) (a := 4) (dst := 5) (n := p) rfl (by omega : p < 2^w)
  let f := d.set 5 (.inl p)
  obtain ⟨z,run,_,out,k,rest⟩ := groupPairs_spec (s := f) (p := p) (q := p)
    ⟨h.one,h.len⟩ rfl rfl h.here h.table fit room.le (by omega) (by omega) space
    (.inr le_rfl) (.inr (by omega)) ((row_at e).mp x) ((row_at e).mp y)
  have slide := exec_copy (s := z) (a := 4) (dst := 6) (n := p)
    (k 4 (by decide)) (by omega : p < 2^w)
  have dec := exec_wordSub (s := z.set 6 (.inl p)) (a := 12) (b := 1) (dst := 12)
    ((k 12 (by decide)).trans h.left) ((k 1 (by decide)).trans h.one) h.fit (by omega)
  rw [Nat.add_sub_cancel] at dec
  refine ⟨_,(prev.within.seq (copy.within.seq (run.seq (slide.seq dec).within))).mono (by omega),
    ⟨⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩,
      (k 0 (by decide)).trans h.zero,rfl,(k 7 (by decide)).trans h.table,rfl,
      (Nat.lt_succ_self m).trans h.fit⟩,?_,?_⟩
  · rw [row_at,labels_refine]
    exact out
  intro j lt sep
  refine rest j ?_ sep
  rintro ⟨i,rfl⟩
  have hi := (finProdFinEquiv (labels e P i,labels e Q i)).isLt
  unfold pairAddress at lt
  omega

theorem step_spec (fit : n < 2^w) (room : a+n*n < 2^w) (P Q : V → V)
    (h : Head n a w (m+1) (p+n) s) (space : p+n+n ≤ a)
    (x : OutputsSlice s.mem p (row e P)) (y : OutputsSlice s.mem (p+n) (row e Q)) :
    ∃ t, ExecWithin w step s t (n*24+10) ∧ Head n a w m p t ∧
      OutputsSlice t.mem p (row e (refineLabels e P Q)) ∧
      ∀ j < a, j < p ∨ p+n ≤ j → t.mem j = s.mem j := by
  obtain ⟨t,run,out,data,keep⟩ := step_frame e fit room P Q h space x y
  exact ⟨_,run,out,data,fun j lt => keep j (.inl lt)⟩

def scan : Block := .loop (belowLength 0 12) step

theorem scan_frame (fit : n < 2^w) (room : a+n*n < 2^w) (P : V → V) (ps : List (V → V))
    (h : Head n a w ps.length (p+ps.length*n) s) (space : p+ps.length*n+n ≤ a)
    (input : OutputsSlice s.mem p ((P :: ps).flatMap (row e))) :
    ∃ t, ExecWithin w scan s t (ps.length*(n*24+12)+2) ∧ Head n a w 0 p t ∧
      OutputsSlice t.mem p ((concreteLevels e P ps).flatMap (row e)) ∧
      ∀ j, j < a ∨ a+n*n ≤ j → j < p ∨ p+ps.length*n ≤ j → t.mem j = s.mem j := by
  have len : (P :: ps).dropLast.length = ps.length := by simp
  have src : OutputsSlice s.mem p ((P :: ps).dropLast.flatMap (row e) ++ row e (last P ps)) := by
    have eq := congrArg (List.flatMap (row e)) (List.dropLast_append_getLast (l := P :: ps) (by simp))
    rw [List.flatMap_append,List.flatMap_singleton] at eq
    unfold last
    rwa [eq]
  have go := Record.scanr_frame (fun j => j < a ∨ a+n*n ≤ j) (fun _ => Or.inl)
    (test := belowLength 0 12) (body := step) (w := w)
    (b := n*24+10) (a := a) (p := p) (row e) (row_length e) (refineLabels e) (Head n a w)
    (fun _ _ _ h => wordLt_eval (Nat.two_pow_pos _) h.fit h.zero h.left)
    (fun _ _ _ x y => step_frame e fit room x y) (P :: ps).dropLast (last P ps)
    (by rw [len]; exact h) (by rw [len]; exact space) src
  rw [len] at go
  exact go

theorem scan_spec (fit : n < 2^w) (room : a+n*n < 2^w) (P : V → V) (ps : List (V → V))
    (h : Head n a w ps.length (p+ps.length*n) s) (space : p+ps.length*n+n ≤ a)
    (input : OutputsSlice s.mem p ((P :: ps).flatMap (row e))) :
    ∃ t, ExecWithin w scan s t (ps.length*(n*24+12)+2) ∧ Head n a w 0 p t ∧
      OutputsSlice t.mem p ((concreteLevels e P ps).flatMap (row e)) ∧
      ∀ j < a, j < p ∨ p+ps.length*n ≤ j → t.mem j = s.mem j := by
  obtain ⟨t,run,out,data,keep⟩ := scan_frame e fit room P ps h space input
  exact ⟨_,run,out,data,fun j lt => keep j (.inl lt)⟩

/-- Locate the last row and place temporary storage immediately after it. -/
def position : Block :=
  .seq (.op (.alu .wordMul 7 ![12,2])) <|
  .seq (.op (.alu .wordAdd 6 ![6,7])) (.op (.alu .wordAdd 7 ![6,2]))

theorem position_spec (head : Bounds s n) (zero : s.regs 0 = .inl 0)
    (num : s.regs 12 = .inl m) (ptr : s.regs 6 = .inl p)
    (small : m < 2^w) (room : p+m*n+n < 2^w) :
    ∃ t, Exec w position s t 3 ∧ Head n (p+m*n+n) w m (p+m*n) t ∧ t.mem = s.mem := by
  unfold position
  refine ⟨_,thenDo 2 (exec_wordMul num head.len small (by omega) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p) (v := m*n) (by exact ptr) rfl (by omega))
      (exec_wordAdd (u := p+m*n) (v := n) rfl (by exact head.len) room),
    ⟨⟨head.one,head.len⟩,zero,rfl,rfl,num,small⟩,rfl⟩

def setup : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 0)) <| .seq (.op (.load 12 1)) <|
  .seq (.op (.const 6 (.word 2))) position

def scratch (n m : ℕ) := 2+m*n+n

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (len : s.mem 0 = .inl n) (count : s.mem 1 = .inl m)
    (small : m < 2^w) (room : scratch n m < 2^w) :
    ∃ t, Exec w setup s t 7 ∧ Head n (scratch n m) w m (2+m*n) t ∧ t.mem = s.mem := by
  unfold scratch at room
  let d := (((s.set 1 (.inl 1)).set 2 (.inl n)).set 12 (.inl m)).set 6 (.inl 2)
  obtain ⟨t,run,out,mem⟩ := position_spec (s := d) (n := n) (m := m)
    ⟨rfl,rfl⟩ zero rfl rfl small room
  unfold setup
  refine ⟨t,thenDo 6 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 5 (exec_read (a := 0) (v := .inl n) ?_ ?_ (Nat.two_pow_pos _)
      (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 4 (exec_read (a := 1) (v := .inl m) rfl ?_ (by omega) (decide_eq_true small)) <|
    thenDo 3 (exec_word (by omega : 2 < 2^w)) run,out,mem⟩
  all_goals first | exact zero | exact len | exact count

def program : Block := .seq setup scan

def cells (m : ℕ) (xs : List (V → V)) : Cells :=
  .inl n :: .inl m :: xs.flatMap (row e)

theorem fits (xs : List (V → V)) (len : xs.length = m+1)
    (small : m < 2^w) (room : scratch n m < 2^w) : InputFits w (cells e m xs) := by
  unfold scratch at room
  constructor
  · rw [cells,List.length_cons,List.length_cons,Record.cells_length _ (row_length e),len,Nat.succ_mul]
    omega
  intro x hx
  simp only [cells,List.mem_cons,List.mem_flatMap] at hx
  rcases hx with rfl|rfl|⟨P,_,mem⟩
  · exact decide_eq_true (by omega : n < 2^w)
  · exact decide_eq_true small
  exact row_valid e P (by omega : n < 2^w) x mem

def Run (P : V → V) (ps : List (V → V)) (w : ℕ) :=
  let src := cells e ps.length (P :: ps)
  let dst := cells e ps.length (concreteLevels e P ps)
  InputFits w src ∧ (∃ j, ExecutesSlice w (program.program 0) (.initList (.inl 0) src) dst j ∧
    j ≤ ps.length*(n*24+12)+10) ∧
    ∀ fuel, Clock.Space w (program.program 0) fuel (.initList (.inl 0) src) (ps.length*(n*24+12)+9)

theorem program_spec (P : V → V) (ps : List (V → V)) (zero : s.regs 0 = .inl 0)
    (src : OutputsSlice s.mem 0 (cells e ps.length (P :: ps)))
    (small : ps.length < 2^w) (room : scratch n ps.length+n*n < 2^w) :
    ∃ t, ExecWithin w program s t (ps.length*(n*24+12)+9) ∧
      Head n (scratch n ps.length) w 0 2 t ∧
      OutputsSlice t.mem 0 (cells e ps.length (concreteLevels e P ps)) := by
  have space : scratch n ps.length < 2^w := by omega
  rw [cells,outputsSlice_cons,outputsSlice_cons] at src
  obtain ⟨d,start,h,mem⟩ := setup_spec zero src.1 src.2.1 small space
  obtain ⟨t,⟨j,le,go⟩,done,out,fr⟩ := scan_spec e (by unfold scratch at space; omega) room P ps h
    le_rfl (by rw [mem]; exact src.2.2)
  have dst : OutputsSlice t.mem 0 (cells e ps.length (concreteLevels e P ps)) := by
    rw [cells,outputsSlice_cons,outputsSlice_cons]
    have keep (i : ℕ) (lt : i < 2) : t.mem i = d.mem i := fr i (by unfold scratch; omega) (.inl lt)
    rw [keep 0 (by decide),keep 1 (by decide),mem]
    exact ⟨src.1,src.2.1,out⟩
  exact ⟨t,(start.seq go).within.mono (by omega),done,dst⟩

theorem run (P : V → V) (ps : List (V → V)) (wide : 8 ≤ w) (small : ps.length < 2^w)
    (room : scratch n ps.length+n*n < 2^w) : Run e P ps w := by
  have space : scratch n ps.length < 2^w := by omega
  have pc : program.size < 2^w :=
    lt_of_lt_of_le (by decide : program.size < 2^8) (Nat.pow_le_pow_right (by decide) wide)
  have src := initial_slice (cells e ps.length (P :: ps))
  obtain ⟨t,go,done,dst⟩ := program_spec e P ps rfl src small room
  have ok := fits e (concreteLevels e P ps) ((concreteLevels_same e P ps).length_eq.symm.trans
    (levels_length P ps)) small space
  have full := Clock.Checked.of_within go
  exact ⟨fits e _ rfl small space,checkedCells full pc done.zero (Nat.two_pow_pos _)
    (by rw [zero_add]; exact ok.1) dst ok.2⟩

end GraphAlgorithms.Congestion.Refinement

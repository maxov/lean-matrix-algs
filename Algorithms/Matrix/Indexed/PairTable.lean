import Algorithms.Matrix.Indexed.PairRows
import Algorithms.Matrix.Workspace.Owners

/-! Two writers operate on the same sparse pattern. The matrix
writer emits the two orientations with opposite constant weights.
The key writer repeats each source row for its two destinations. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.PairRows
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n w p q r lo hi : ℕ} {s : D} {xs : List (Fin n × Fin m)} {a b : ℝ}

def part (c : Part) : Block := .seq (Record.emit 4 1 [16]) (gather c)

def payload (c : Part) (a b : ℝ) (xs : List (Fin n × Fin m)) : Cells :=
  .inl ((xs.filter keep).length*2) :: column c a b xs

theorem part_spec (c : Part) (space : Space xs p r lo hi w)
    (count : (xs.filter keep).length*2 < 2^w) :
    Record.Writer w 4 lo hi (Input xs p r a b) (part c) (payload c a b xs)
      (2+(1+(xs.length*18+2))) := by
  apply Record.Writer.seq (xs := [.inl ((xs.filter keep).length*2)])
    (ys := column c a b xs) _ (gather_spec c space)
  apply Record.Writer.emit (one := 1) (is := [16]) space.wide (by decide) (by decide)
    (fun _ h => ⟨h.one,congrArg List.singleton h.count⟩)
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact decide_eq_true count
  exact fun _ _ h => h.stable space

def setup : Block :=
  .seq (.op (.load 2 5)) <| .seq (.op (.alu .wordAdd 6 ![5,1])) <|
  .seq (.op (.alu .wordAdd 7 ![6,2])) <| .seq (.op (.alu .wordAdd 7 ![7,1])) <|
  .seq (.op (.const 11 (.word 0))) (.op (.alu .neg 14 ![15]))

theorem setup_spec {v : Fin n → ℝ}
    (src : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (wt : s.regs 15 = .inr b) (count : s.regs 16 = .inl ((xs.filter keep).length*2))
    (data : OutputsSlice s.mem p (Workspace.coordinateCells xs v))
    (fit : p+1+xs.length+1+xs.length < 2^w) :
    ∃ t, Exec w setup s t 6 ∧ Input xs (p+1) (p+1+xs.length+1) (-b) b t ∧
      t.regs 4 = s.regs 4 ∧ t.mem = s.mem := by
  unfold Workspace.coordinateCells at data
  obtain ⟨rows,rest⟩ := splitCells data
  obtain ⟨cols,_⟩ := splitCells rest
  rw [List.length_cons,List.length_map,← Nat.add_assoc,Nat.add_right_comm] at cols
  obtain ⟨size,row⟩ := outputsSlice_cons.mp rows
  obtain ⟨_,col⟩ := outputsSlice_cons.mp cols
  have get := exec_read (dst := 2) src size (by omega : p < 2^w)
    (decide_eq_true (show xs.length < 2^w by omega))
  let u := s.set 2 (.inl xs.length)
  have step := exec_wordAdd (x := u) (dst := 6) (a := 5) (b := 1) (u := p) (v := 1)
    src one (by omega : p+1 < 2^w)
  let z := u.set 6 (.inl (p+1))
  have next := exec_wordAdd (x := z) (dst := 7) (a := 6) (b := 2) rfl rfl
    (by omega : p+1+xs.length < 2^w)
  let l := z.set 7 (.inl (p+1+xs.length))
  have inc := exec_wordAdd (x := l) (dst := 7) (a := 7) (b := 1) rfl one
    (by omega : p+1+xs.length+1 < 2^w)
  let d := l.set 7 (.inl (p+1+xs.length+1))
  have zero := exec_word (s := d) (dst := 11) (by omega : 0 < 2^w)
  have neg := exec_neg (s := d.set 11 (.inl 0)) (a := 15) (dst := 14) (x := b) (w := w) wt
  refine ⟨_,get.seq (step.seq (next.seq (inc.seq (zero.seq neg)))),
    ⟨one,rfl,rfl,rfl,rfl,rfl,wt,count,?_,?_⟩,rfl,rfl⟩
  · intro i
    simpa [d,l,z,u,Data.set] using row i.val (by simp)
  intro i
  simpa [d,l,z,u,Data.set] using col i.val (by simp)

inductive Output where
  | matrix | keys

def Output.body : Output → Block
  | .matrix => .seq (part .row) (.seq (part .col) (part .weight))
  | .keys => gather .key

def Output.cells (o : Output) (b : ℝ) (xs : List (Fin n × Fin m)) : Cells :=
  match o with
  | .matrix => payload .row (-b) b xs ++ (payload .col (-b) b xs ++ payload .weight (-b) b xs)
  | .keys => column .key (-b) b xs

def Output.time (o : Output) (k : ℕ) :=
  match o with
  | .matrix => 6+3*(k*18+5)
  | .keys => 6+(k*18+3)

def Output.code (o : Output) : Block := .seq setup o.body

theorem Output.spec (o : Output) {v : Fin n → ℝ}
    (src : s.regs 5 = .inl p) (dest : s.regs 4 = .inl q) (one : s.regs 1 = .inl 1)
    (wt : s.regs 15 = .inr b) (count : s.regs 16 = .inl ((xs.filter keep).length*2))
    (data : OutputsSlice s.mem p (Workspace.coordinateCells xs v))
    (small : 2*n < 2^w) (fit : m < 2^w)
    (room : p+(Workspace.coordinateCells xs v).length < 2^w)
    (wide : q+(o.cells b xs).length < 2^w)
    (apart : p+(Workspace.coordinateCells xs v).length ≤ q ∨ q+(o.cells b xs).length ≤ p) :
    ∃ t, ExecWithin w o.code s t (o.time xs.length) ∧
      OutputsSlice t.mem q (o.cells b xs) ∧
      ∀ j, j < q ∨ q+(o.cells b xs).length ≤ j → t.mem j = s.mem j := by
  simp only [Workspace.coordinateCells,List.length_append,List.length_cons,List.length_map] at room apart
  have len := List.length_filter_le keep xs
  obtain ⟨t,start,h,ptr,mem⟩ := setup_spec src one wt count data (by omega : _ < 2^w)
  have space : Space xs (p+1) (p+1+xs.length+1) q (q+(o.cells b xs).length) w :=
    ⟨small,fit,by omega,by omega,wide,by omega⟩
  have writer : Record.Writer w 4 q (q+(o.cells b xs).length)
      (Input xs (p+1) (p+1+xs.length+1) (-b) b) o.body (o.cells b xs)
      (o.time xs.length - 6) := by
    cases o with
    | keys =>
      rw [show Output.keys.time xs.length - 6 = 1+(xs.length*18+2) by simp only [time]; omega]
      exact gather_spec .key space
    | matrix =>
      have num : (xs.filter keep).length*2 < 2^w := by omega
      rw [show Output.matrix.time xs.length - 6 =
        (2+(1+(xs.length*18+2)))+((2+(1+(xs.length*18+2)))+(2+(1+(xs.length*18+2))))
          by simp only [time]; omega]
      exact (part_spec .row space num).seq ((part_spec .col space num).seq (part_spec .weight space num))
  obtain ⟨e,go,_,_,out,fr⟩ := writer q t le_rfl le_rfl h (ptr.trans dest)
  exact ⟨e,(start.within.seq go).mono (by cases o <;> simp only [time] <;> omega),out,
    fun j hj => (fr j hj).trans (congrFun mem j)⟩

end MatrixAlgorithms.Indexed.PairRows

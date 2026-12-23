import Algorithms.Matrix.JohnsonLindenstrauss.Theory.Dimension
import Algorithms.Matrix.JohnsonLindenstrauss.Fixed
import Computation.Algebraic.Literal

/-!
# Online JL from a point cloud and two field tolerances

The dimension-selection loop uses a field comparison and a multiplication
per round. Its count is written over the first tolerance. The rest of the
code is the fixed one-bit projection pipeline.
-/
noncomputable section
namespace MatrixAlgorithms.JL.Batch.Automatic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open RAMLib.Online MatrixAlgorithms.Kernel MatrixAlgorithms.JL.Dimension
variable {m n k w i : ℕ} {A : Dense.Mat m n} {s : D} {ε δ : ℝ}

def input (A : Dense.Mat m n) (ε δ : ℝ) : Cells :=
  Dense.tableEnc.encode ⟨m,n,A⟩ ++ [.inr ε,.inr δ]

private def start : Block :=
  .seq Dense.tableHeader <| .seq (.op (.load 6 5)) <| .seq (loadAt 7 7 5 1) <|
  .seq (.op (.load 8 0)) <| .seq (.op (.alu .toField 8 ![8])) <|
  .seq (.op (.alu .mul 8 ![8,8])) <| .seq (.op (.alu .add 8 ![8,8])) <|
  .seq (.op (.alu .mul 6 ![6,6])) <| .seq (.op (.const 9 (.rational (1/8)))) <|
  .seq (.op (.alu .mul 6 ![6,9])) <| .seq (.op (.const 9 (.rational 1))) <|
  .seq (.op (.alu .add 6 ![9,6])) <| .seq (.op (.alu .mul 7 ![7,6])) (.op (.copy 9 1))

private def test : Cond real 24 := .test .lt ![7,8]

private def advance : Block :=
  .seq (.op (.alu .mul 7 ![7,6])) (.op (.alu .wordAdd 9 ![9,1]))

def choose : Block := .seq start (.seq (.loop test advance) (.op (.store 5 9)))

private structure Active (A : Dense.Mat m n) (ε δ : ℝ) (i : ℕ) (s : D) : Prop where
  table : OutputsSlice s.mem 0 (Dense.tableEnc.encode ⟨m,n,A⟩)
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  ptr : s.regs 5 = .inl (3+m*n)
  factor : s.regs 6 = .inr (rate ε)
  power : s.regs 7 = .inr (δ * rate ε ^ (i+1))
  goal : s.regs 8 = .inr (2 * ((m^2 : ℕ) : ℝ))
  idx : s.regs 9 = .inl (i+1)

private theorem start_spec (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (input A ε δ)) (hm : m < 2^w)
    (room : 3+m*n+1 < 2^w) :
    ∃ t, Exec w start s t 19 ∧ Active A ε δ 0 t := by
  unfold input at cells
  obtain ⟨first,last⟩ := splitCells cells
  rw [Dense.table_length, zero_add, outputsSlice_cons, outputsSlice_cons] at last
  obtain ⟨eps,delta,_⟩ := last
  have stored := Dense.table_slice.mp first
  obtain ⟨d,go,h,eq⟩ := Dense.header_spec zero stored (by change 3+m*n < 2^w; omega)
  let u := (1/8:ℚ)
  let v := (1 + (ε*ε)*(u:ℝ))
  have val : v = rate ε := by norm_num [v,u,rate]; ring
  refine ⟨_,thenDo 14 go <|
    thenDo 13 (exec_read h.next ((congrFun eq _).trans eps) (by change 3+m*n < 2^w; omega) rfl) <|
    thenDo 11 (exec_loadFieldAt (a := 3+m*n) (i := 1) (by exact h.next)
      (by exact h.one) room (by exact (congrFun eq _).trans delta)) <|
    thenDo 10 (exec_read (a := 0) (v := .inl m) (by exact h.zero)
      (by exact (congrFun eq _).trans stored.rows) (Nat.two_pow_pos w) (decide_eq_true hm)) <|
    thenDo 9 (exec_toField (i := m) rfl hm) <|
    thenDo 8 (exec_mul (x := (m:ℝ)) (y := (m:ℝ)) rfl rfl) <|
    thenDo 7 (exec_add (x := (m:ℝ)*m) (y := (m:ℝ)*m) rfl rfl) <|
    thenDo 6 (exec_mul (x := ε) (y := ε) rfl rfl) <|
    thenDo 5 (exec_rational w u) <|
    thenDo 4 (exec_mul (x := ε*ε) (y := (u:ℝ)) rfl rfl) <|
    thenDo 3 exec_one <|
    thenDo 2 (exec_add (x := 1) (y := ε*ε*(u:ℝ)) rfl rfl) <|
    thenDo 1 (exec_mul (x := δ) (y := v) rfl rfl)
      (exec_copy (n := 1) (by exact h.one) (by omega)),
    ⟨fun i hi => (congrFun eq _).trans (first i hi), h.zero,h.one,h.next,?_,?_,?_,rfl⟩⟩
  · exact congrArg Sum.inr val
  · change Sum.inr (α := ℕ) (δ * v) = _
    rw [val, pow_one]
  change Sum.inr (α := ℕ) ((m:ℝ)*m + m*m) = _
  rw [Nat.cast_pow,two_mul,sq]


private theorem Active.step (h : Active A ε δ i s) (fit : i+2 < 2^w) :
    ∃ t, Exec w advance s t 2 ∧ Active A ε δ (i+1) t := by
  refine ⟨_,thenDo 1 (exec_mul h.power h.factor)
    (exec_wordAdd (u := i+1) (v := 1) (by exact h.idx) (by exact h.one) fit),
    ⟨h.table,h.zero,h.one,h.ptr,h.factor,?_,h.goal,rfl⟩⟩
  rw [pow_succ _ (i+1),← mul_assoc]
  rfl

variable (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ)
local notation "J" => rounds (m^2) he small hd
local notation "K" => count (m^2) he small hd
include he small hd

private theorem Active.guard (h : Active A ε δ i s) (le : i ≤ J) :
    test.eval w s = some (decide (i < J)) := by
  refine (lt_eval w h.power h.goal).trans ?_
  rcases le.eq_or_lt with rfl|lt
  · have stop : ¬ δ * rate ε ^ (J+1) < 2 * ((m^2 : ℕ) : ℝ) := not_lt.mpr (pass _ he small hd)
    rw [decide_eq_false stop, decide_eq_false (lt_irrefl J)]
  rw [decide_eq_true (before _ he small hd lt), decide_eq_true lt]

theorem choose_spec (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (input A ε δ)) (hm : m < 2^w)
    (room : 3+m*n+1 < 2^w) (fit : K < 2^w) :
    ∃ t, ExecWithin w choose s t (4*J+22) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (front A K) ∧ WritesIn w choose s ↑(Fixed.scratch m n K) := by
  obtain ⟨d,go,h⟩ := start_spec zero cells hm room
  let I (i u : ℕ) (_ : Unit) (s : D) := Active A ε δ i s ∧ K < 2^u
  obtain ⟨t,run,⟨last,_⟩,_⟩ := Realizes.foldRange (c := test) (body := advance) (m := J)
    I (fun _ _ => ()) (fun _ _ => 2)
    (fun _ _ _ _ le v => v.1.guard he small hd le)
    (by
      intro i hi u _ z v
      obtain ⟨x,exec,next⟩ := v.1.step (show i+2 < 2^u from lt_of_le_of_lt
        (Nat.succ_le_succ hi) v.2)
      exact ⟨x,exec.within,⟨next,v.2⟩,trivial⟩)
    (F := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) w () d ⟨h,fit⟩
  have val : t.regs 9 = .inl K := last.idx
  have put := Exec.store (x := t) (k := w) (src := 9) (addr := 5) (a := 3+m*n)
    (by simp [real,model,address,last.ptr,show 3+m*n < 2^w by omega])
    (by simp [real,model,admissible,val,fit])
  rw [val] at put
  refine ⟨_,(go.within.seq (run.seq put.within)).mono ?_,last.zero,?_,?_⟩
  rotate_left 2
  · refine AtOps.seq go.within (WritesIn.read (by decide))
      (AtOps.seq run (WritesIn.read (by decide)) (WritesIn.store (a := 3+m*n) ?_ ?_))
    · simp [real,model,address,last.ptr,show 3+m*n < 2^w by omega]
    simp only [Fixed.scratch,Finset.mem_coe,Finset.mem_Ico,Batch.last,base]
    omega
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  unfold front
  apply joinSlices
  · intro i hi
    have v := last.table i hi
    rw [Dense.table_length] at hi
    change i < 3+m*n at hi
    simpa [Data.write,ne_of_lt hi] using v
  rw [Dense.table_length,zero_add,outputsSlice_cons]
  exact ⟨by simp [Data.write],fun i hi => (Nat.not_lt_zero _ hi).elim⟩


def code := Fixed.fromSetup (.seq choose Fixed.setup)

def list := code.program 16

def time (m n k : ℕ) := Fixed.time m n k + 4*k + 18

omit he small hd in
theorem input_fits (A : Dense.Mat m n) (hw : width m n k ≤ w) :
    InputFits w (input A ε δ) := by
  have cap := (space_of_width hw).2
  unfold last base at cap
  refine ⟨?_,?_⟩
  · rw [input,List.length_append,Dense.table_length]
    change 3+m*n+2 ≤ 2^w
    omega
  intro x hx
  rw [input,List.mem_append,List.mem_cons,List.mem_singleton] at hx
  rcases hx with hx|rfl|rfl
  · exact (Dense.table_fits A (by omega : m < 2^w) (by omega) (by omega)).2 _ hx
  · rfl
  rfl

/-- A width bound at the realized dimension suffices for the exact program. -/
theorem exact (A : Dense.Mat m n) (hw : width m n K ≤ w) :
    Fixed.Verified list (input A ε δ) w (time m n K) A K ε δ := by
  obtain ⟨pc,cap⟩ := space_of_width hw
  unfold last base at cap
  have wide : 2^1 < 2^w := by omega
  have size : code.size < 2^w :=
    lt_of_lt_of_le (by decide : code.size < 2^8) (Nat.pow_le_pow_right (by decide) pc)
  obtain ⟨a,first,zero,ready,writes⟩ := choose_spec he small hd (s := initial (input A ε δ))
    rfl (initial_slice _) (by omega : m < 2^w) (by omega) (by omega)
  obtain ⟨b,go,h⟩ := Fixed.setup_spec (wide := wide) hw zero ready
  have budget : time m n K =
      Buffer.deadline (Source.coin w wide) (4*J+22+13) (n*K) (Fixed.suffixTime m n K) := by
    rw [time, Fixed.time_eq (wide := wide)]
    unfold Buffer.deadline count
    omega
  rw [budget]
  exact h.verify hw (input_fits A hw) (first.seq go.within)
    (AtOps.seq first writes (WritesIn.read (by decide))) size he small hd (rows_le (m^2) he small hd)

/-- Take a dense point cloud with ε and δ as exact fields. The returned
table carries its actual dimension k in the header. The width may be
chosen using only the closed upper bound on k. -/
theorem project_all (A : Dense.Mat m n) (hw : width m n (upper (m^2) ε δ) ≤ w) :
    ∃ k, rows (m^2) ε δ ≤ k ∧ k ≤ upper (m^2) ε δ ∧
      Fixed.Verified list (input A ε δ) w (time m n k) A k ε δ := by
  have le := count_le (m^2) he small hd
  refine ⟨K, rows_le _ he small hd,le,exact he small hd A ?_⟩
  apply le_trans _ hw
  apply Cslib.WordRAM.logWidth_mono le_rfl
  unfold last
  have left := Nat.mul_le_mul_left m le
  have right := Nat.mul_le_mul_left n le
  have prod := Nat.mul_le_mul_right n left
  omega

end MatrixAlgorithms.JL.Batch.Automatic

import Algorithms.Matrix.Order.WeightedMedian

/-! Compare the two weighted second moments with one signed sum. Equal keys contribute zero. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def contribution (a x d : ℝ) :=
  (if x < a then d*(x-a)^2 else 0) - (if a < x then d*(x-a)^2 else 0)

def moment : Block :=
  .seq (loadAt 8 10 17 3) <| .seq (loadAt 9 10 7 3) <|
  .seq (.op (.alu .sub 10 ![9,19])) <| .seq (.op (.alu .mul 8 ![8,10])) <|
  .seq (.op (.alu .mul 8 ![8,10])) <|
  .branch (.test .lt ![19,9]) (.op (.alu .sub 8 ![20,8])) .skip

theorem moment_one {i : Fin n} (key : s.regs 7 = .inl p) (mass : s.regs 17 = .inl q)
    (idx : s.regs 3 = .inl i.val) (center : s.regs 19 = .inr a) (zero : s.regs 20 = .inr 0)
    (data : Holds s p x) (weights : Holds s q d) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) :
    ∃ t, Exec w moment s t 9 ∧ t.regs 8 = .inr (contribution a (x i) (d i)) := by
  have read := exec_loadFieldAt (dst := 8) (tmp := 10) mass idx
    (by omega : q+i.val < 2^w) (weights i)
  let m := loaded s (q+i.val) (p+i.val) (d i) (x i)
  let y := x i-a
  let z := d i*y*y
  let u := ((m.set 10 (.inr y)).set 8 (.inr (d i*y))).set 8 (.inr z)
  have sub := exec_sub (w := w) (dst := 10) (s := m) (b := 19) (a := 9) (x := x i) rfl center
  have mul := exec_mul (w := w) (dst := 8) (s := m.set 10 (.inr y)) (a := 8) (b := 10)
    (x := d i) (y := y) rfl rfl
  have sq := exec_mul (w := w) (dst := 8) (s := (m.set 10 (.inr y)).set 8 (.inr (d i*y)))
    (a := 8) (b := 10) (x := d i*y) (y := y) rfl rfl
  have test := lt_eval w (show u.regs 19 = .inr a from center) (show u.regs 9 = .inr (x i) from rfl)
  have neg := exec_sub (w := w) (s := u) (dst := 8) (a := 20) (b := 8)
    (x := 0) (y := z) zero rfl
  have left := exec_loadFieldAt (s := (s.set 10 (.inl (q+i.val))).set 8 (.inr (d i)))
    (base := 7) (index := 3) (tmp := 10) (dst := 9) (a := p) (i := i.val)
    (by exact key) (by exact idx) (by omega : p+i.val < 2^w) (data i)
  by_cases lt : a < x i
  · refine ⟨_,read.seq (left.seq (sub.seq (mul.seq (sq.seq
      (.branch_pos (test.trans (by simp [lt])) neg))))),?_⟩
    change Sum.inr (0-z) = _
    simp [contribution,lt,lt.not_gt,z,y,pow_two,mul_assoc]
  refine ⟨u,read.seq (left.seq (sub.seq (mul.seq (sq.seq
    (.branch_neg (test.trans (by simp [lt])) .skip))))),?_⟩
  change Sum.inr z = _
  rcases (le_of_not_gt lt).eq_or_lt with eq|lo
  · simp [z,y,contribution,eq]
  simp [contribution,lo,lt,z,y,pow_two,mul_assoc]


def score (x d : Vec n) (a : ℝ) := ∑ i, contribution a (x i) (d i)
def moments : Block := .seq (.op (.const 20 (.rational 0))) (reduce moment)

theorem momentsAt_spec (h : Vectors x d s z q) (center : s.regs 19 = .inr a)
    (size : n < 2^w) (sep : z+n ≤ q) (room : q+n ≤ 2^w) :
    ∃ t, ExecWithin w moments s t (1+(1+(1+(n*13+2)))) ∧
      t.regs 11 = .inr (score x d a) ∧ t.regs 20 = .inr 0 ∧
      t.regs 19 = .inr a ∧ Vectors x d t z q ∧ t.mem = s.mem := by
  let m := s.set 20 (.inr 0)
  have head : Bounds m n := ⟨h.one,h.len⟩
  obtain ⟨t,run,res,keep,mem⟩ := reduce_spec (element := moment) (b := 9)
    (fun i => contribution a (x i) (d i)) head size (by
      intro i u k same idx
      obtain ⟨v,e,out⟩ := moment_one (w := w) (x := x) (d := d) (p := q) (q := z)
        ((k 7 (by decide)).trans h.keys) ((k 17 (by decide)).trans h.weights) idx
        ((k 19 (by decide)).trans center) (show u.regs 20 = .inr 0 from k 20 (by decide))
        (fun j => (congrFun same _).trans (h.data j))
        (fun j => (congrFun same _).trans (h.mass j)) room (by omega)
      have fr := Frame.scratch e.within {8,9,10} (by decide)
      exact ⟨v,e.within,out,(fr.reg 3 (by decide)).trans idx,fr.reg 11 (by decide),
        fun j hj => fr.reg j ((show ∀ j : Reg, Protected j → j ∉ ({8,9,10} : Set Reg)
          by decide) j hj),fr.mem_eq⟩)
  exact ⟨t,exec_zero.within.seq run,res,keep 20 (by decide),(keep 19 (by decide)).trans center,
    ⟨⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩,
      (keep 0 (by decide)).trans h.zero,(keep 7 (by decide)).trans h.keys,
      (keep 17 (by decide)).trans h.weights,fun j => (congrFun mem _).trans (h.data j),
      fun j => (congrFun mem _).trans (h.mass j)⟩,mem⟩

theorem moments_spec (h : Vectors x d s) (center : s.regs 19 = .inr a)
    (room : n+2+n ≤ 2^w) :
    ∃ t, ExecWithin w moments s t (1+(1+(1+(n*13+2)))) ∧
      t.regs 11 = .inr (score x d a) ∧ t.regs 20 = .inr 0 ∧
      t.regs 19 = .inr a ∧ Vectors x d t ∧ t.mem = s.mem :=
  momentsAt_spec h center (by omega) (by omega) room

end
end MatrixAlgorithms.Tournament

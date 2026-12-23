import Algorithms.Graph.MaxFlow.Theory.Entries
import Algorithms.Matrix.Sparse.Generate
import Computation.Algebraic.Select
import Computation.Algebraic.Equality

/-! Decode a record address, choose the incident endpoint, then emit
the signed coordinate or its coefficient. Equal endpoint labels always
produce a zero coefficient, including in the absolute operator. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
open MatrixAlgorithms Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {s t : D} {w k m i j x y p : ℕ} {b d : Bool} {c h : ℝ}

abbrev work : Set Reg := {5,6,7,8,9,10,11,12,13,14}
abbrev Stable (s t : D) := Frame (M := real) work ∅ s t

def parse : Block :=
  .seq (.op (.const 13 (.word 2))) <| .seq (.op (.const 14 (.word 4))) <|
  .seq (.op (.alu .wordDiv 8 ![3,14])) <| .seq (.op (.alu .wordMod 9 ![3,13])) <|
  .seq (.op (.alu .wordDiv 10 ![3,13])) <| .seq (.op (.alu .wordMod 10 ![10,13])) <|
  .seq (.op (.alu .wordDiv 11 ![8,15])) (.op (.alu .wordMod 8 ![8,15]))

structure Index (s : D) (i j : ℕ) (b d : Bool) : Prop where
  row : s.regs 8 = .inl j
  endpoint : s.regs 9 = .inl d.toNat
  sign : s.regs 10 = .inl b.toNat
  level : s.regs 11 = .inl i
  two : s.regs 13 = .inl 2

theorem parse_spec (wide : 4 < 2^w) (fit : k < 2^w) (size : m < 2^w) (lt : j < m)
    (eq : k = (m*i+j)*4+b.toNat*2+d.toNat)
    (idx : s.regs 3 = .inl k) (num : s.regs 15 = .inl m) :
    ∃ t, Exec w parse s t 8 ∧ Index t i j b d ∧ Stable s t := by
  have go : Exec w parse s _ 8 :=
    thenDo 7 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 6 (exec_word wide) <|
    thenDo 5 (exec_wordDiv (by exact idx) rfl fit wide (by decide)) <|
    thenDo 4 (exec_wordMod (by exact idx) rfl fit (by omega : 2 < 2^w) (by decide)) <|
    thenDo 3 (exec_wordDiv (by exact idx) rfl fit (by omega : 2 < 2^w) (by decide)) <|
    thenDo 2 (exec_wordMod rfl rfl (by omega : k/2 < 2^w) (by omega : 2 < 2^w) (by decide)) <|
    thenDo 1 (exec_wordDiv rfl (by exact num) (by omega : k/4 < 2^w) size (by omega))
      (exec_wordMod rfl (by exact num) (by omega : k/4 < 2^w) size (by omega))
  have a : k/4 = m*i+j ∧ k%2 = d.toNat ∧ k/2%2 = b.toNat := by
    cases b <;> cases d <;> simp at * <;> omega
  have l : k/4/m = i := by
    rw [a.1,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt lt,zero_add]
  have r : k/4%m = j := by rw [a.1,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  refine ⟨_,go,⟨?_,?_,?_,?_,rfl⟩,?_,fun _ _ => rfl⟩
  · exact congrArg Sum.inl r
  · exact congrArg Sum.inl a.2.1
  · exact congrArg Sum.inl a.2.2
  · exact congrArg Sum.inl l
  intro v hv
  simp [work] at hv
  simp [Data.set,hv]

def choose : Block := .branch (.test .wordEq ![9,1])
  (.seq (.op (.copy 8 5)) (.op (.copy 8 8))) (.op (.copy 8 6))

theorem choose_spec (wide : 1 < 2^w) (a : x < 2^w) (b : y < 2^w)
    (one : s.regs 1 = .inl 1) (ep : s.regs 9 = .inl d.toNat)
    (left : s.regs 5 = .inl x) (right : s.regs 6 = .inl y) :
    ∃ t, Exec w choose s t 3 ∧ t.regs 8 = .inl (if d then x else y) ∧
      Frame (M := real) {8} ∅ s t := by
  have test := wordEq_eval (by cases d; exact Nat.zero_lt_one.trans wide; exact wide : d.toNat < 2^w) wide ep one
  cases d
  · exact ⟨_,.branch_neg (n := 1) (test.trans rfl) (exec_copy right b),rfl,.set ..⟩
  exact ⟨_,.branch_pos (n := 2) (test.trans rfl)
    ((exec_copy left a).seq (exec_copy (a := 8) rfl a)),rfl,(Frame.set ..).trans (.set ..)⟩

def signedColumn : Block :=
  .seq (.op (.alu .wordSub 8 ![8,1])) <| .seq (.op (.alu .wordMul 8 ![8,13]))
    (.op (.alu .wordAdd 8 ![8,10]))

theorem signedColumn_spec (wide : 2 < 2^w) (pos : 1 ≤ x) (hi : x < 2^w)
    (fit : (x-1)*2+b.toNat < 2^w) (one : s.regs 1 = .inl 1)
    (key : s.regs 8 = .inl x) (sign : s.regs 10 = .inl b.toNat) (two : s.regs 13 = .inl 2) :
    ∃ t, Exec w signedColumn s t 3 ∧ t.regs 8 = .inl ((x-1)*2+b.toNat) ∧ Stable s t := by
  have go : Exec w signedColumn s _ 3 :=
    thenDo 2 (exec_wordSub key one hi pos) <|
    thenDo 1 (exec_wordMul rfl (by exact two) (by omega : x-1 < 2^w) wide (by omega))
      (exec_wordAdd rfl (by exact sign) fit)
  refine ⟨_,go,rfl,?_,fun _ _ => rfl⟩
  intro v hv
  simp [work] at hv
  simp [Data.set,hv]

def mark (ab : Bool) : Block :=
  if ab then .seq (.op (.copy 8 8)) (.op (.copy 8 8))
  else .branch (.test .wordEq ![10,9]) (.op (.alu .neg 8 ![8])) .skip

theorem mark_spec (ab : Bool) (wide : 1 < 2^w)
    (value : s.regs 8 = .inr c) (sign : s.regs 10 = .inl b.toNat)
    (ep : s.regs 9 = .inl d.toNat) :
    ∃ t, Exec w (mark ab) s t 2 ∧
      t.regs 8 = .inr (if ab then c else if b = d then -c else c) ∧
      Frame (M := real) {8} ∅ s t := by
  have bound (b : Bool) : b.toNat < 2^w := by cases b; exact Nat.zero_lt_one.trans wide; exact wide
  have test := wordEq_eval (bound b) (bound d) sign ep
  cases ab
  · simp only [mark,Bool.false_eq_true,ite_false]
    by_cases h : b = d
    · rw [ite_eq_left h]
      exact ⟨_,.branch_pos (n := 1) (test.trans (by simp [h])) (exec_neg value),rfl,.set ..⟩
    rw [ite_eq_right h]
    exact ⟨_,.branch_neg (n := 0) (test.trans (by cases b <;> cases d <;> simp_all)) .skip,
      value,.refl _⟩
  exact ⟨_,(exec_realCopy value).seq (exec_realCopy (b := 8) rfl),rfl,
    (Frame.set ..).trans (.set ..)⟩

def signedWeight (ab : Bool) : Block :=
  .seq (loadAt 11 12 21 8) <| .seq (.op (.alu .add 11 ![11,11])) <|
  .seq (.op (.copy 8 7)) <| .seq (checkedDiv 8 11 12) <|
  .seq (mark ab) (setBitIf (.test .wordEq ![5,6]) 8 false)

theorem signedWeight_spec (ab : Bool) (wide : 1 < 2^w) (a : x < 2^w) (f : y < 2^w)
    (fit : p+k < 2^w) (ptr : s.regs 21 = .inl p) (key : s.regs 8 = .inl k)
    (cost : s.mem (p+k) = .inr h) (cap : s.regs 7 = .inr c)
    (left : s.regs 5 = .inl x) (right : s.regs 6 = .inl y)
    (sign : s.regs 10 = .inl b.toNat) (ep : s.regs 9 = .inl d.toNat) :
    ∃ t, Exec w (signedWeight ab) s t 12 ∧
      t.regs 8 = .inr (scalar ab b d x y c h) ∧ Stable s t := by
  obtain ⟨t,go,div,_,fr⟩ := checkedDiv_spec (s := ((((s.set 12 (.inl (p+k))).set 11
    (.inr h)).set 11 (.inr (h+h))).set 8 (.inr c))) (a := 8) (b := 11) (flag := 12)
    (x := c) (y := h+h) w rfl rfl (by decide) (by decide)
  obtain ⟨u,m,val,g⟩ := mark_spec (b := b) (d := d) ab wide div
    ((fr.reg 10 (by decide)).trans sign) ((fr.reg 9 (by decide)).trans ep)
  have test := wordEq_eval a f (a := 5) (b := 6)
    ((g.reg 5 (by decide)).trans ((fr.reg 5 (by decide)).trans left))
    ((g.reg 6 (by decide)).trans ((fr.reg 6 (by decide)).trans right))
  obtain ⟨v,z,out,kp⟩ := setBitIf_spec false test val
  refine ⟨v,?_,out,?_,?_⟩
  · exact thenDo 10 (exec_loadFieldAt ptr key fit cost) <|
      thenDo 9 (exec_add (x := h) (y := h) rfl rfl) <|
      thenDo 8 (exec_realCopy (by exact cap)) (go.seq (m.seq z))
  · intro j hj
    simp [work] at hj
    rw [kp.reg j (by simp [hj]),g.reg j (by simp [hj]),fr.reg j (by simp [hj])]
    simp [Data.set,hj]
  · intro j _
    rw [kp.mem_eq,g.mem_eq,fr.mem_eq]
    rfl

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries

import Algorithms.Graph.FairFlow.Resume

/-! Compute the draw stride from the length actually sampled. The two
divisions are exact, including when there are no vertices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} {b q w n m a p H endAt : ℕ} {s t : Data real 25}
local notation "K" => confidence b b

def stride : Code real 25 :=
  .seq (.op (.const 13 (.word 72))) <| .seq (.op (.alu .wordMul 13 ![13,24])) <|
  .seq (.op (.alu .wordDiv 10 ![10,24])) (.op (.alu .wordDiv 10 ![10,13]))

def header : Code real 25 := .seq stride (Algebraic.Record.emit 4 1 [12,13,10])

theorem header_spec (h : Decoded s p q b n m) (pos : 0 < b)
    (space : q+signCount b n+3 < 2^w) (fit : depth b < 2^w) :
    ∃ t, Exec w header s t 10 ∧
      Incidences.Input (view (localReg 1) t) n (q+signCount b n+3) (edgeBase p m) ∧
      t.regs 24 = .inl b ∧ OutputsSlice t.mem (q+signCount b n) (metadata q b n) ∧
      ∀ j, j < q+signCount b n ∨ q+signCount b n+3 ≤ j → t.mem j = s.mem j := by
  let width := gameRounds b K*n
  have wd : 0 < depth b := by unfold depth; omega
  have hb : b < 2^w := by unfold depth at fit; omega
  have total : signCount b n < 2^w := by omega
  have first : signCount b n / b = depth b*width := Nat.mul_div_cancel_left _ pos
  have second : depth b*width / depth b = width := Nat.mul_div_cancel_left _ wd
  have bound : depth b*width < 2^w := first ▸ (Nat.div_le_self (signCount b n) b).trans_lt total
  have small : width < 2^w := (Nat.le_mul_of_pos_left _ wd).trans_lt bound
  let u := (((s.set 13 (.inl 72)).set 13 (.inl (depth b))).set 10
    (.inl (signCount b n / b))).set 10 (.inl (signCount b n / b / depth b))
  have run : Exec w stride s u 4 := by
    unfold stride
    refine thenDo 3 (exec_word (by unfold depth at fit; omega : 72 < 2^w)) <|
      thenDo 2 (exec_wordMul (i := 72) (j := b) rfl (by exact h.count)
        (by unfold depth at fit; omega) hb fit) <|
      thenDo 1 (exec_wordDiv (i := signCount b n) (j := b)
        (by exact h.len) (by exact h.count) total hb pos)
        (exec_wordDiv (i := signCount b n / b) (j := depth b) rfl rfl
          ((Nat.div_le_self ..).trans_lt total) fit wd)
  have values : [12,13,10].map u.regs = metadata q b n := by
    have last : u.regs 10 = .inl width := congrArg Sum.inl (by rw [first,second])
    simp only [List.map_cons,List.map_nil,last,metadata]
    rw [show u.regs 12 = .inl q from h.table]
    rfl
  obtain ⟨t,go,addr,out,keep,rest⟩ := Algebraic.Record.emit_spec (s := u) (ptr := 4) (one := 1)
    (p := q+signCount b n) (w := w) [12,13,10] h.input.dir h.input.one
    (by decide) (by decide) space values (by
      simp [Algebraic.Record.Valid,admissible,metadata,fit,show q < 2^w by omega,show gameRounds b K*n < 2^w from small])
  exact ⟨t,run.seq go,⟨⟨(keep 1 (by decide)).trans h.input.one,(keep 2 (by decide)).trans h.input.len⟩,
    (keep 0 (by decide)).trans h.input.zero,addr,(keep 7 (by decide)).trans h.input.graph⟩,
    (keep 24 (by decide)).trans h.count,out.slice,rest⟩

end GraphAlgorithms.Congestion.Network.Traversal

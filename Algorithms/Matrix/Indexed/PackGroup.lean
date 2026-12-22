import Algorithms.Matrix.Indexed.GroupStream
import Algorithms.Matrix.Indexed.Stable
import Algorithms.Matrix.Core.Copy

/-! Append a length-prefixed group to a stream. Empty groups consume
no header. The source cursor advances by the number of keys consumed. -/
noncomputable section
namespace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Sequence RAMLib.Algebraic
variable {V : Type} {n w p q : ℕ} {s : D} (e : V ≃ Fin n)

theorem Stable.keys_valid (xs : List V) (fit : n < 2^w) :
    Record.Valid w (Stable.keys e xs) := by
  intro v hv
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hv
  simp only [Stable.cell,List.mem_singleton] at hx
  subst v
  simp [admissible]
  omega

theorem Stable.keys_eq (ys : List V) : Stable.keys e ys = ys.map (fun v => .inl (e v).val) := by
  induction ys <;> simp_all [Stable.keys,Stable.cell]

namespace GroupStream

def pack (xs : List V) := (BlockLabels.leaf xs).groups.flatMap (input e)

theorem pack_cons (x : V) (xs : List V) :
    pack e (x::xs) = .inl (x::xs).length :: Stable.keys e (x::xs) := by
  simp [pack,BlockLabels.leaf,input,keys,Stable.keys_eq]

def appendGroup : Block :=
  .branch (belowLength 0 2)
    (.seq (Record.emit 19 1 [2]) <| .seq (.op (.copy 4 19)) <| .seq (Kernel.copy 14) <|
      .seq (.op (.alu .wordAdd 19 ![19,2])) (.op (.alu .wordAdd 14 ![14,2]))) .skip

theorem appendGroup_spec (xs : List V) (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (len : s.regs 2 = .inl xs.length) (cur : s.regs 14 = .inl p) (dst : s.regs 19 = .inl q)
    (fit : n < 2^w) (endAt : p+xs.length < 2^w)
    (gap : q+(pack e xs).length ≤ p) (src : OutputsSlice s.mem p (Stable.keys e xs)) :
    ∃ t, ExecWithin w appendGroup s t (xs.length*7+10) ∧
      t.regs 14 = .inl (p+xs.length) ∧ t.regs 19 = .inl (q+(pack e xs).length) ∧
      OutputsSlice t.mem q (pack e xs) ∧ Kernel.Outside s t q (pack e xs).length := by
  have test := wordLt_eval (Nat.two_pow_pos w) (by omega : xs.length < 2^w) zero len
  by_cases pos : 0 < xs.length
  · have eq : pack e xs = .inl xs.length :: Stable.keys e xs := by
      cases xs with
      | nil => contradiction
      | cons x xs => exact pack_cons e x xs
    rw [eq,List.length_cons,Stable.keys_length] at gap ⊢
    obtain ⟨d,put,out,header,keep,rest⟩ := Record.emit_spec [2] dst one (by decide) (by decide)
      (by simp; omega : q+([2] : List Reg).length < 2^w) (vs := [.inl xs.length])
      (by simp [len]) (by simp [Record.Valid,admissible]; omega)
    change d.regs 19 = .inl (q+1) at out
    have move := exec_copy (dst := 4) out (by omega : q+1 < 2^w)
    let u := d.set 4 (.inl (q+1))
    obtain ⟨z,copy,keys,live,frame⟩ := Kernel.copySlice (s := u) (n := xs.length)
      (src := 14) (p := q+1) (q := p) (w := w)
      ⟨(keep 1 (by decide)).trans one,(keep 2 (by decide)).trans len⟩ rfl
      ((keep 14 (by decide)).trans cur) (by decide) (by omega) (by omega) endAt.le (.inr (by omega))
      (Stable.keys_length e xs) (Record.keepSlice src fun j lo _ => rest j (.inr (by simp; omega)))
      (Stable.keys_valid e xs fit)
    have size : z.regs 2 = .inl xs.length := (live 2 (by decide)).trans ((keep 2 (by decide)).trans len)
    have inc := exec_wordAdd (dst := 19) ((live 19 (by decide)).trans out) size
      (by omega : q+1+xs.length < 2^w)
    have adv := exec_wordAdd (x := z.set 19 (.inl (q+1+xs.length))) (a := 14) (b := 2)
      (dst := 14) (u := p) ((live 14 (by decide)).trans ((keep 14 (by decide)).trans cur)) size endAt
    have run := put.seq (move.seq (copy.seq (inc.seq adv)))
    refine ⟨_,⟨_,?_,.branch_pos (test.trans (by simp [pos])) run⟩,rfl,?_,
      outputsSlice_cons.mpr ⟨(frame q (.inl (by omega))).trans header.1,keys⟩,?_⟩
    · simp; omega
    · rw [show q+(xs.length+1) = q+1+xs.length by omega]; rfl
    intro j hj
    exact (frame j (by omega)).trans (rest j (by simp; omega))
  have nil := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
  subst xs
  exact ⟨s,⟨2,by simp,.branch_neg (test.trans (by simp)) .skip⟩,cur,dst,
    by simp [pack,BlockLabels.leaf,OutputsSlice],fun _ _ => rfl⟩

end GroupStream
end MatrixAlgorithms.Indexed

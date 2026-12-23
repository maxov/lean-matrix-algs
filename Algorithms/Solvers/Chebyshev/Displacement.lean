import Algorithms.Solvers.Preconditioning.Step

/-!
# Maintaining the Chebyshev displacement in place

The direction vector immediately follows the preconditioned residual.
One pass updates the displacement. A second adds it to the iterate.
-/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Kernel Operator

variable {n p w : ℕ} {s : D} {x v r : Vec n} {β α : ℝ}

/-- Initialize all displacement cells, even on dirty workspace. -/
def clear : Block :=
  .seq (.op (.alu .wordAdd 4 ![23,14])) <| .seq (.op (.const 8 (.rational 0)))
    (alloc 4 14 11 1 8)

theorem clear_spec (h : Header s n) (ptr : s.regs 23 = .inl p)
    (room : p+n+n < 2^w) :
    ∃ t, Exec w clear s t (4*n+5) ∧ Preserves s t ∧
      Holds t (p+n) (0 : Vec n) ∧ Outside s t (p+n) n := by
  have init := exec_wordAdd (dst := 4) ptr h.rows (by omega : p+n < 2^w)
  let a := s.set 4 (.inl (p+n))
  have zero := exec_zero (s := a) (w := w) (dst := 8)
  obtain ⟨t,run,_,_,_,out,fr⟩ := alloc_spec (s := a.set 8 (.inr 0)) (ptr := 4)
    (len := 14) (limit := 11) (one := 1) (value := 8) (v := .inr 0) (base := p+n)
    (n := n) rfl h.rows h.one rfl room rfl (by decide) (by decide) (by decide)
  have ex : Exec w clear s t (4*n+5) := by
    rw [show 4*n+5 = 1+(1+(4*n+3)) by omega]
    exact init.seq (zero.seq run)
  exact ⟨t,ex,preserves ex.within rfl,fun j => out j j.isLt,
    fun j hj => fr.mem j (by simp; omega)⟩

def mix : Block :=
  update (.seq (pair 4) <| .seq (.op (.alu .mul 8 ![6,8])) <|
    .seq (.op (.alu .mul 10 ![7,9])) (.op (.alu .add 8 ![8,10])))

theorem mix_spec (head : Bounds s n) (left : s.regs 4 = .inl (p+n))
    (right : s.regs 5 = .inl p) (momentum : s.regs 6 = .inr β)
    (rate : s.regs 7 = .inr α) (room : p+n+n < 2^w)
    (old : Holds s (p+n) v) (corr : Holds s p r) :
    ∃ t, Exec w mix s t (1+(n*12+2)) ∧ Writes w mix s (p+n) n ∧
      Holds t (p+n) (β • v + α • r) ∧ Keep s t ∧ Outside s t (p+n) n := by
  refine zipWith_spec (b := 3) (f := fun u v => β*u + α*v)
    (op := .seq (.op (.alu .mul 8 ![6,8])) <| .seq (.op (.alu .mul 10 ![7,9]))
      (.op (.alu .add 8 ![8,10]))) rfl ?_ head left right left (by decide) room.le
    (by omega) room.le (by omega) (by omega) (by omega) old corr
  intro d y z k hy hz
  have a := exec_mul (w := w) (dst := 8) ((k 6 (by decide)).trans momentum) hy
  have b := exec_mul (s := d.set 8 (.inr (β*y))) (w := w) (a := 7) (b := 9)
    (dst := 10) (x := α) (y := z) ((k 7 (by decide)).trans rate) hz
  refine ⟨_,a.seq (b.seq (exec_add (x := β*y) (y := α*z) rfl rfl)),rfl,
    ⟨?_,fun _ _ => rfl⟩⟩
  intro j hj
  simp at hj
  simp [Data.set,hj]

private def locate : Block :=
  .seq (.op (.alu .wordAdd 4 ![23,14])) <| .seq (.op (.copy 5 23)) <|
  .op (.copy 2 14)

def moveAt (current : Reg) : Block :=
  .seq locate <| .seq mix <| .seq (.op (.copy 5 4)) <|
  .seq (.op (.copy 4 current)) Kernel.add

theorem moveAt_spec {q : ℕ} {current : Reg} (h : Header s n) (ptr : s.regs 23 = .inl p)
    (momentum : s.regs 6 = .inr β) (rate : s.regs 7 = .inr α)
    (cursor : s.regs current = .inl q) (live : Live current)
    (before : q+n ≤ p) (room : p+n+n < 2^w) (cur : Holds s q x)
    (old : Holds s (p+n) v) (corr : Holds s p r) :
    ∃ t, ExecWithin w (moveAt current) s t (22*n+11) ∧ Preserves s t ∧
      Holds t q (x + (β • v + α • r)) ∧ Holds t (p+n) (β • v + α • r) ∧
      ∀ j, (j < q ∨ q+n ≤ j) → j < p+n ∨ p+n+n ≤ j → t.mem j = s.mem j := by
  let a := ((s.set 4 (.inl (p+n))).set 5 (.inl p)).set 2 (.inl n)
  have setup : Exec w locate s a 3 := by
    unfold locate
    exact thenDo 2 (exec_wordAdd ptr h.rows (by omega)) <|
      thenDo 1 (exec_copy (n := p) (by exact ptr) (by omega))
        (exec_copy (n := n) (by exact h.rows) (by omega))
  obtain ⟨t,go,_,out,k,rest⟩ := mix_spec (s := a) (n := n) ⟨h.one,rfl⟩ rfl rfl
    momentum rate room old corr
  let u := (t.set 5 (.inl (p+n))).set 4 (.inl q)
  have first := exec_copy (dst := 5) ((k 4 (by decide)).trans (rfl : a.regs 4 = .inl (p+n)))
    (by omega : p+n < 2^w)
  have one := (k 1 (by decide)).trans (show a.regs 1 = .inl 1 from h.one)
  have stable := (by decide : ∀ j : Reg, Live j → j ≠ 5) current live
  have addr := ((Preconditioned.saveRegs k) current live).trans
    ((preserves setup.within rfl current live).trans cursor)
  have second := exec_copy (s := t.set 5 (.inl (p+n))) (a := current) (n := q) (dst := 4)
    ((Function.update_of_ne stable _ _).trans addr) (by omega : q < 2^w)
  obtain ⟨z,run,_,sum,_,fr⟩ := add_spec (s := u) (n := n) (p := q) (q := p+n) (x := x)
    ⟨one,(k 2 (by decide)).trans rfl⟩ rfl rfl (by omega : n < 2^w)
    (by omega) room.le (by omega) (fun j => (rest _ (by omega)).trans (cur j)) out
  have full : ExecWithin w (moveAt current) s z (22*n+11) := by
    exact (setup.seq (go.seq (first.seq (second.seq run)))).within.mono (by omega)
  exact ⟨z,full,preserves full rfl,sum,fun j => (fr _ (by omega)).trans (out j),
    fun j hj hj' => (fr _ hj).trans (rest _ hj')⟩

def move : Block := moveAt 1

theorem move_spec (h : Header s n) (ptr : s.regs 23 = .inl p)
    (momentum : s.regs 6 = .inr β) (rate : s.regs 7 = .inr α)
    (before : 1+n ≤ p) (room : p+n+n < 2^w) (cur : Holds s 1 x)
    (old : Holds s (p+n) v) (corr : Holds s p r) :
    ∃ t, ExecWithin w move s t (22*n+11) ∧ Preserves s t ∧
      Holds t 1 (x + (β • v + α • r)) ∧ Holds t (p+n) (β • v + α • r) ∧
      ∀ j, (j < 1 ∨ 1+n ≤ j) → j < p+n ∨ p+n+n ≤ j → t.mem j = s.mem j :=
  moveAt_spec h ptr momentum rate h.one (by decide) before room cur old corr

end MatrixAlgorithms.Chebyshev.RAM

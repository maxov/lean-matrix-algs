import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Indexed.Compact

/-! A gather and conditional move for group tests. A strict violation sets the flag, otherwise preserve it. -/
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {m n p q r w h : ℕ} {s t : D} {index : Fin m → Fin n} {cap total : Vec n}
    {flags weights : Vec m} {K : ℝ}

def mark (index : Fin m → Fin n) (total cap : Vec n) (K : ℝ) (flags : Vec m) : Vec m :=
  fun i => if K*cap (index i) < total (index i) then 1 else flags i

def checkKey : Block :=
  .seq (loadAt 8 10 4 3) <| .seq (loadAt 9 10 7 3) <|
  .seq (loadAt 10 11 15 9) <| .seq (loadAt 9 11 12 9) <|
  .seq (.op (.alu .mul 10 ![16,10])) (replaceIf (.test .lt ![10,9]) 8 17)

theorem checkKey_spec {i : Fin m}
    (key : s.regs 7 = .inl q) (out : s.regs 4 = .inl p) (idx : s.regs 3 = .inl i.val)
    (totals : s.regs 12 = .inl r) (capacity : s.regs 15 = .inl h)
    (scale : s.regs 16 = .inr K) (unit : s.regs 17 = .inr 1)
    (hp : p+m ≤ 2^w) (hq : q+m ≤ 2^w) (hr : r+n ≤ 2^w) (hh : h+n ≤ 2^w)
    (prev : s.mem (p+i.val) = .inr (flags i)) (id : s.mem (q+i.val) = .inl (index i).val)
    (sum : s.mem (r+(index i).val) = .inr (total (index i)))
    (bound : s.mem (h+(index i).val) = .inr (cap (index i))) :
    ∃ t, Exec w checkKey s t 11 ∧ t.regs 8 = .inr (mark index total cap K flags i) ∧
      t.regs 3 = .inl i.val ∧ Keep s t ∧ t.mem = s.mem := by
  let j := index i
  let a := (s.set 10 (.inl (p+i.val))).set 8 (.inr (flags i))
  let b := (a.set 10 (.inl (q+i.val))).set 9 (.inl j.val)
  let c := (b.set 11 (.inl (h+j.val))).set 10 (.inr (cap j))
  let d := (c.set 11 (.inl (r+j.val))).set 9 (.inr (total j))
  let e := d.set 10 (.inr (K*cap j))
  have f := exec_loadFieldAt (dst := 8) (tmp := 10) out idx (by omega : p+i.val < 2^w) prev
  have g := exec_loadWordAt (dst := 9) (tmp := 10) (s := a) (base := 7) (index := 3)
    (a := q) (i := i.val) key idx (by omega : q+i.val < 2^w) (by omega : j.val < 2^w) id
  have bnd := exec_loadFieldAt (dst := 10) (tmp := 11) (s := b) (base := 15) (index := 9)
    (a := h) (i := j.val) capacity rfl (by omega : h+j.val < 2^w) bound
  have acc := exec_loadFieldAt (dst := 9) (tmp := 11) (s := c) (base := 12) (index := 9)
    (a := r) (i := j.val) totals rfl (by omega : r+j.val < 2^w) sum
  have mul := exec_mul (w := w) (dst := 10) (s := d) (a := 16) (b := 10)
    (x := K) (y := cap j) scale rfl
  have test := lt_eval w (show e.regs 10 = .inr (K*cap j) from rfl)
    (show e.regs 9 = .inr (total j) from rfl)
  obtain ⟨t,move,res,_⟩ := replaceIf_spec (show e.regs 8 = .inr (flags i) from rfl)
    (show e.regs 17 = .inr 1 from unit) test
  have run : Exec w checkKey s t 11 := f.seq (g.seq (bnd.seq (acc.seq (mul.seq move))))
  have fr := Frame.scratch run.within {8,9,10,11} (by decide)
  exact ⟨t,run,res,(fr.reg 3 (by decide)).trans idx,
    fun l hl => fr.reg l ((show ∀ l : Reg, Protected l → l ∉ ({8,9,10,11} : Set Reg)
      by decide) l hl),fr.mem_eq⟩

theorem mark_spec (head : Bounds s m) (key : s.regs 7 = .inl q)
    (out : s.regs 4 = .inl p) (totals : s.regs 12 = .inl r) (capacity : s.regs 15 = .inl h)
    (scale : s.regs 16 = .inr K) (unit : s.regs 17 = .inr 1)
    (sep : p+m ≤ q) (lt : q+m ≤ h) (le : h+n ≤ r) (fit : r+n < 2^w)
    (prev : Holds s p flags) (ids : Indices s q index)
    (sum : Holds s r total) (bound : Holds s h cap) :
    ∃ t, Exec w (update checkKey) s t (1+(m*16+2)) ∧
      Holds t p (mark index total cap K flags) ∧ Keep s t ∧ Outside s t p m := by
  obtain ⟨t,run,_,out,keep,rest⟩ := update_spec (b := 11) (element := checkKey)
    (v := mark index total cap K flags) head out (by omega : m < 2^w) (by omega) (by decide) (by
      intro i d a
      exact checkKey_spec (index := index) (flags := flags) (total := total) (cap := cap)
        ((a.keep 7 (by decide)).trans key) ((a.keep 4 (by decide)).trans out) a.idx
        ((a.keep 12 (by decide)).trans totals) ((a.keep 15 (by decide)).trans capacity)
        ((a.keep 16 (by decide)).trans scale) ((a.keep 17 (by decide)).trans unit)
        (by omega) (by omega) (by omega) (by omega) ((a.rest _ (by omega)).trans (prev i))
        ((a.rest _ (by omega)).trans (ids i)) ((a.rest _ (by omega)).trans (sum _))
        ((a.rest _ (by omega)).trans (bound _)))
  exact ⟨t,run,out,keep,rest⟩

end
end MatrixAlgorithms.Indexed.Mark

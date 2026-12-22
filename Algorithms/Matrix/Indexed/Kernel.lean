import Algorithms.Matrix.Indexed.Scatter

/-! Indexed reads and additive updates. The array of indices occupies one
word per entry. A gather may replace the index array as it consumes it.
A scatter must preserve every index and contribution until its last use. -/

namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
noncomputable section

def Indices {m n : ℕ} (s : D) (p : ℕ) (index : Fin m → Fin n) :=
  ∀ j, s.mem (p + j.val) = .inl (index j).val

variable {n m w p q r : ℕ} {s : D} {index : Fin m → Fin n} {x : Vec n} {v : Vec m}

def gather : Block := update (.seq (loadAt 9 10 7 3) (loadAt 8 10 5 9))

theorem gather_spec (head : Bounds s m) (dest : s.regs 4 = .inl p)
    (source : s.regs 5 = .inl q) (keys : s.regs 7 = .inl r)
    (fit : m < 2^w) (hp : p+m ≤ 2^w) (hq : q+n ≤ 2^w) (hr : r+m ≤ 2^w)
    (safe : q+n ≤ p ∨ p+m ≤ q) (next : r+m ≤ p ∨ p ≤ r)
    (hx : Holds s q x) (hi : Indices s r index) :
    ∃ t, Exec w gather s t (1 + (m*9+2)) ∧
      Writes w gather s p m ∧
      Holds t p (x ∘ index) ∧ Keep s t ∧ Outside s t p m := by
  apply update_spec (b := 4) head dest fit hp rfl
  intro j d h
  have hk := (h.keep 7 (by decide)).trans keys
  have hs := (h.keep 5 (by decide)).trans source
  have key := exec_loadWordAt (dst := 9) (tmp := 10) hk h.idx (by omega : r+j.val < 2^w)
    (by omega : (index j).val < 2^w) ((h.rest _ (by omega)).trans (hi j))
  have data := exec_loadFieldAt (s := (d.set 10 (.inl (r+j.val))).set 9 (.inl (index j).val))
    (dst := 8) (tmp := 10) (base := 5) (index := 9) (a := q) (i := (index j).val)
    (x := x (index j)) (by exact hs) rfl (by omega : q+(index j).val < 2^w)
    ((h.rest _ (by omega)).trans (hx (index j)))
  refine ⟨_, (key.seq data), rfl, h.idx, ?_, rfl⟩
  intro l hl
  obtain ⟨_, h8, h9, h10, _⟩ := protected_ne hl
  simp [Data.set, h8, h9, h10]

def scatterAdd : Block := scatter (.seq (loadAt 9 10 7 3) (loadAt 8 10 6 3))

theorem scatterAdd_spec (head : Bounds s m) (dest : s.regs 4 = .inl p)
    (values : s.regs 6 = .inl q) (keys : s.regs 7 = .inl r)
    (fit : m < 2^w) (hp : p+n ≤ 2^w) (hq : q+m ≤ 2^w) (hr : r+m ≤ 2^w)
    (safe : q+m ≤ p ∨ p+n ≤ q) (sep : r+m ≤ p ∨ p+n ≤ r)
    (hx : Holds s p x) (hv : Holds s q v) (hi : Indices s r index) :
    ∃ t, Exec w scatterAdd s t (1 + (m*11+2)) ∧
      Writes w scatterAdd s p n ∧
      Holds t p (scattered index v x) ∧ Keep s t ∧ Outside s t p n := by
  apply scatter_spec (b := 4) index v x head dest fit hp hx rfl
  intro j d keep rest idx
  have hk := (keep 7 (by decide)).trans keys
  have hs := (keep 6 (by decide)).trans values
  have key := exec_loadWordAt (dst := 9) (tmp := 10) hk idx (by omega : r+j.val < 2^w)
    (by omega : (index j).val < 2^w) ((rest _ (by omega)).trans (hi j))
  have data := exec_loadFieldAt (s := (d.set 10 (.inl (r+j.val))).set 9 (.inl (index j).val))
    (dst := 8) (tmp := 10) (base := 6) (index := 3) (a := q) (i := j.val)
    (x := v j) (by exact hs) (by exact idx) (by omega : q+j.val < 2^w)
    ((rest _ (by omega)).trans (hv j))
  refine ⟨_, key.seq data, rfl, rfl, idx, ?_, rfl⟩
  intro l hl
  obtain ⟨_, h8, h9, h10, _⟩ := protected_ne hl
  simp [Data.set, h8, h9, h10]

/-- Scatter an indexed stream into an uninitialized buffer. Only the
destination buffer is written. The two inputs may lie on either side. -/
def scatterFresh : Block :=
  zeroScatter (.seq (loadAt 9 10 7 3) (loadAt 8 10 6 3))

theorem scatterFresh_spec (head : Bounds s m) (dest : s.regs 4 = .inl p)
    (cur : s.regs 13 = .inl p) (rows : s.regs 14 = .inl n)
    (values : s.regs 6 = .inl q) (keys : s.regs 7 = .inl r)
    (room : p+n < 2^w) (hq : q+m < 2^w) (hr : r+m < 2^w)
    (safe : q+m ≤ p ∨ p+n ≤ q) (sep : r+m ≤ p ∨ p+n ≤ r)
    (hv : Holds s q v) (hi : Indices s r index) :
    ∃ t, Exec w scatterFresh s t (4*n+m*11+7) ∧ Holds t p (scattered index v 0) ∧
      RAMLib.Frame (M := real) {3,8,9,10,11,13} (Set.Ico p (p+n)) s t := by
  have pass := zeroScatter_spec (element := .seq (loadAt 9 10 7 3) (loadAt 8 10 6 3))
    (result := scattered index v 0) (b := m*11) cur rows head.one room
  obtain ⟨t,run,_,out,_,frame⟩ := pass (by
    intro f regs rest zeros
    exact scatterAdd_spec (index := index) (v := v)
      ⟨(regs 1 (by decide)).trans head.one,(regs 2 (by decide)).trans head.len⟩
      ((regs 4 (by decide)).trans dest) ((regs 6 (by decide)).trans values)
      ((regs 7 (by decide)).trans keys) (by omega) room.le hq.le hr.le safe sep zeros
      (fun i => (rest _ (by omega)).trans (hv i))
      (fun i => (rest _ (by omega)).trans (hi i)))
  exact ⟨t,run,out,frame⟩

end
end MatrixAlgorithms.Kernel

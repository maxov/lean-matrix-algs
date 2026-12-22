import Algorithms.Matrix.Indexed.Group

/-! Intersect two partitions represented by label arrays. The result may
replace either array. Direct addressing reserves a quadratic address range
but the two scans only store at actual keys and output positions. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {n w p q r a : ℕ} {s : D} {x y : Fin n → Fin n}

def pairAddress (a : ℕ) (x y : Fin n → Fin n) (i : Fin n) :=
  a + (finProdFinEquiv (x i,y i)).val

def pairKey : Block :=
  .seq (loadAt 8 10 5 3) <| .seq (loadAt 9 10 6 3) <|
  .seq (.op (.alu .wordMul 8 ![2,8])) <| .seq (.op (.alu .wordAdd 9 ![9,8]))
    (.op (.alu .wordAdd 9 ![7,9]))

theorem pairKey_spec (head : Bounds s n) (left : s.regs 5 = .inl q) (right : s.regs 6 = .inl r)
    (table : s.regs 7 = .inl a) (fit : n < 2^w) (room : a+n*n ≤ 2^w)
    (l : q+n ≤ a) (h : r+n ≤ a) (j : Fin n) (idx : s.regs 3 = .inl j.val)
    (xj : s.mem (q+j.val) = .inl (x j).val) (yj : s.mem (r+j.val) = .inl (y j).val) :
    AddressAt w pairKey (pairAddress a x y) 7 j s := by
  have bound : (y j).val+n*(x j).val < n*n := (finProdFinEquiv (x j,y j)).isLt
  have first := exec_loadWordAt (dst := 8) (tmp := 10) left idx
    (by omega : q+j.val < 2^w) ((x j).isLt.trans fit) xj
  let d := (s.set 10 (.inl (q+j.val))).set 8 (.inl (x j).val)
  have second := exec_loadWordAt (s := d) (base := 6) (index := 3) (dst := 9) (tmp := 10)
    (a := r) (i := j.val) right idx (by omega : r+j.val < 2^w) ((y j).isLt.trans fit) yj
  let e := (d.set 10 (.inl (r+j.val))).set 9 (.inl (y j).val)
  have mul := exec_wordMul (s := e) (a := 2) (b := 8) (dst := 8) head.len rfl fit
    ((x j).isLt.trans fit) (by omega)
  let f := e.set 8 (.inl (n*(x j).val))
  have add := exec_wordAdd (x := f) (a := 9) (b := 8) (dst := 9) rfl rfl
    (by omega : (y j).val+n*(x j).val < 2^w)
  let g := f.set 9 (.inl ((y j).val+n*(x j).val))
  have pos := exec_wordAdd (x := g) (a := 7) (b := 9) (dst := 9) table rfl
    (by omega : a+((y j).val+n*(x j).val) < 2^w)
  refine ⟨_,first.seq (second.seq (mul.seq (add.seq pos))),rfl,idx,?_,rfl⟩
  intro i hi
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hi
  simp [g,f,e,d,Data.set,h8,h9,h10]

def groupPairs : Block := groupBy pairKey

theorem groupPairs_spec (head : Bounds s n) (dest : s.regs 4 = .inl p)
    (left : s.regs 5 = .inl q) (right : s.regs 6 = .inl r) (table : s.regs 7 = .inl a)
    (fit : n < 2^w) (room : a+n*n ≤ 2^w) (dst : p+n ≤ a) (l : q+n ≤ a) (h : r+n ≤ a)
    (lx : q+n ≤ p ∨ p ≤ q) (ly : r+n ≤ p ∨ p ≤ r) (xs : Indices s q x) (ys : Indices s r y) :
    ∃ t, ExecWithin w groupPairs s t (n*24+6) ∧
      WritesIn w groupPairs s (Set.range (pairAddress a x y) ∪ Set.Ico p (p+n)) ∧
      Indices t p (lastMatch fun i => (x i,y i)) ∧ Keep s t ∧
      ∀ z, z ∉ Set.range (pairAddress a x y) → z < p ∨ p+n ≤ z → t.mem z = s.mem z := by
  have eq : lastMatch (pairAddress a x y) = lastMatch (fun i => (x i,y i)) := by
    apply lastMatch_congr
    intro i j
    rw [pairAddress,pairAddress,Nat.add_left_cancel_iff,← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  rw [← eq]
  apply groupBy_spec (b := 7) head dest fit (by omega) _ _ rfl
  · intro j d keep frame idx
    have early (z : ℕ) (lt : z < a) : z ∉ Set.range (pairAddress a x y) := by
      rintro ⟨i,rfl⟩
      unfold pairAddress at lt; omega
    exact pairKey_spec ⟨(keep 1 (by decide)).trans head.one,(keep 2 (by decide)).trans head.len⟩
      ((keep 5 (by decide)).trans left) ((keep 6 (by decide)).trans right)
      ((keep 7 (by decide)).trans table) fit room l h j idx
      ((frame _ (early _ (by omega)) (by omega)).trans (xs j))
      ((frame _ (early _ (by omega)) (by omega)).trans (ys j))
  · intro j
    unfold pairAddress
    omega
  intro j
  unfold pairAddress
  omega

end MatrixAlgorithms.Kernel

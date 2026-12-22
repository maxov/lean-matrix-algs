import Algorithms.Matrix.Indexed.Group

/-! Group a selection of rows by a global label array. Scratch space
is indexed by the global labels, but only selected labels are touched. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {n m k w p q r a : ℕ} {s : D} {rows : Fin m → Fin n} {labels : Fin n → Fin k}

def labelAddress (a : ℕ) (rows : Fin m → Fin n) (labels : Fin n → Fin k) (i : Fin m) :=
  a+(labels (rows i)).val

def lookupLabel : Block :=
  .seq (loadAt 8 10 5 3) <| .seq (loadAt 9 10 6 8) (.op (.alu .wordAdd 9 ![7,9]))

def groupLabels : Block := groupBy lookupLabel

theorem groupLabels_spec (head : Bounds s m) (dest : s.regs 4 = .inl p)
    (sel : s.regs 5 = .inl q) (keys : s.regs 6 = .inl r) (table : s.regs 7 = .inl a)
    (room : a+k < 2^w) (dst : p+m ≤ a) (l : q+m ≤ p ∨ a+k ≤ q)
    (h : r+n ≤ p ∨ a+k ≤ r) (selFit : q+m < 2^w) (keyFit : r+n < 2^w)
    (xs : Indices s q rows) (ys : Indices s r labels) :
    ∃ t, ExecWithin w groupLabels s t (m*20+6) ∧
      WritesIn w groupLabels s (Set.range (labelAddress a rows labels) ∪ Set.Ico p (p+m)) ∧
      Indices t p (lastMatch (labels ∘ rows)) ∧ Keep s t ∧
      ∀ z, z < p ∨ a+k ≤ z → t.mem z = s.mem z := by
  have eq : lastMatch (labelAddress a rows labels) = lastMatch (labels ∘ rows) := by
    apply lastMatch_congr
    intro i j
    simp [labelAddress,Fin.ext_iff]
  rw [← eq]
  have lim (i) : a ≤ labelAddress a rows labels i ∧ labelAddress a rows labels i < a+k := by
    unfold labelAddress
    omega
  have off (z) (hz : z < p ∨ a+k ≤ z) : z ∉ Set.range (labelAddress a rows labels) := by
    rintro ⟨i,rfl⟩
    have := lim i
    omega
  obtain ⟨t,go,writes,out,keep,rest⟩ := groupBy_spec (b := 5) (element := lookupLabel)
    (addr := labelAddress a rows labels) head dest (by omega : m < 2^w) (by omega)
    (fun i => (lim i).2.trans room) (fun i => .inr (dst.trans (lim i).1)) rfl (by
      intro j d kept fr idx
      have same (z) (hz : z < p ∨ a+k ≤ z) := fr z (off z hz) (by omega)
      have first := exec_loadWordAt (dst := 8) (tmp := 10) ((kept 5 (by decide)).trans sel) idx
        (by omega : q+j.val < 2^w) (by omega : (rows j).val < 2^w)
        ((same _ (by omega)).trans (xs j))
      let u := (d.set 10 (.inl (q+j.val))).set 8 (.inl (rows j).val)
      have second := exec_loadWordAt (s := u) (base := 6) (index := 8) (dst := 9) (tmp := 10)
        (a := r) (i := (rows j).val) ((kept 6 (by decide)).trans keys) rfl
        (by omega : r+(rows j).val < 2^w) (by omega : (labels (rows j)).val < 2^w)
        ((same _ (by omega)).trans (ys (rows j)))
      let v := (u.set 10 (.inl (r+(rows j).val))).set 9 (.inl (labels (rows j)).val)
      have addr := exec_wordAdd (x := v) (a := 7) (b := 9) (dst := 9)
        ((kept 7 (by decide)).trans table) rfl ((lim j).2.trans room)
      refine ⟨_,first.seq (second.seq addr),rfl,idx,?_,rfl⟩
      intro i hi
      obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hi
      simp [v,u,Data.set,h8,h9,h10])
  exact ⟨t,go,writes,out,keep,fun z hz => rest z (off z hz) (by omega)⟩

end MatrixAlgorithms.Kernel

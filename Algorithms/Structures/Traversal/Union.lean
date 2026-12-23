module
public import Algorithms.Structures.Traversal.UnionFind

/-! Find two representatives and link the smaller component to the
larger one. Both old representatives survive for callers that need to
detect whether the partition changed. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.UnionFind
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {n p w : ℕ} {s : Data real 24} {d : DisjointSets n} {a b : Fin n}

def link (i j : Fin 24) : Code real 24 :=
  .seq (storeAt j 8 18 i) (storeAt 14 8 18 j)

private theorem link_spec (h : Table d p w s) (ha : d.rep a = a) (hb : d.rep b = b)
    (ne : a ≠ b) (small : d.mass a ≤ d.mass b) {i j : Fin 24} (safe : j ≠ 8)
    (ra : s.regs i = .inl a.val) (rb : s.regs j = .inl b.val)
    (total : s.regs 14 = .inl (n+(d.mass a+d.mass b))) :
    ∃ t, Exec w (link i j) s t 4 ∧ Table (d.link ha hb ne small) p w t ∧
      ∀ x, x < p ∨ p+n ≤ x → t.mem x = s.mem x := by
  have := h.wide
  have := h.room
  have := d.sum_le ha hb ne
  have first := exec_storeWordAt h.base ra (by omega : p+a.val < 2^w) safe rb (by omega)
  let u := (s.set 8 (.inl (p+a.val))).write (p+a.val) (.inl b.val)
  have second := exec_storeWordAt (s := u) (base := 18) (index := j) (src := 14) (tmp := 8)
    h.base (by simpa [u,Data.write,Data.set,safe] using rb)
    (by omega : p+b.val < 2^w) (by decide) total (by omega)
  let t := (u.set 8 (.inl (p+b.val))).write (p+b.val) (.inl (n+(d.mass a+d.mass b)))
  have rest (x : ℕ) (l : x ≠ p+a.val) (r : x ≠ p+b.val) : t.mem x = s.mem x := by
    simp [t,u,Data.write,Data.set,Function.update_of_ne l,Function.update_of_ne r]
  refine ⟨t,first.seq second,⟨h.len,h.base,h.wide,h.room,?_⟩,fun x hx => rest x (by omega) (by omega)⟩
  intro x
  by_cases left : x = a
  · subst x
    simp [t,u,Data.write,Data.set,cell,DisjointSets.link,ha,ne.symm,
      Function.update_of_ne (by omega : p+a.val ≠ p+b.val)]
  by_cases right : x = b
  · subst x
    simp [t,Data.write,cell,DisjointSets.link,hb,ne.symm]
  rw [rest _ (by omega) (by omega),h.data]
  have same : (if d.rep x = a then b else d.rep x) = x ↔ d.rep x = x := by
    split <;> grind
  simp only [cell,DisjointSets.link,same,Function.update_of_ne left,Function.update_of_ne right]

def combine : Code real 24 :=
  .seq (.op (.alu .wordSub 14 ![12,17])) <|
  .seq (.op (.alu .wordAdd 14 ![14,13])) <|
  .branch (belowLength 13 12) (link 11 10) (link 10 11)

def merge : Code real 24 :=
  .branch (.test .wordEq ![10,11]) .skip combine

theorem merge_spec (h : Table d p w s) (i j : Fin n)
    (ri : s.regs 10 = .inl (d.rep i).val) (rj : s.regs 11 = .inl (d.rep j).val)
    (si : s.regs 12 = .inl (n+d.mass (d.rep i))) (sj : s.regs 13 = .inl (n+d.mass (d.rep j))) :
    ∃ t, ExecWithin w merge s t 10 ∧ Table (d.union i j) p w t ∧
      ∀ x, x < p ∨ p+n ≤ x → t.mem x = s.mem x := by
  have := h.wide
  have test := wordEq_eval (by omega : (d.rep i).val < 2^w) (by omega : (d.rep j).val < 2^w) ri rj
  unfold DisjointSets.union
  split
  next eq =>
    exact ⟨s,⟨1,by decide,.branch_pos (n := 0) (test.trans (by simp [eq])) .skip⟩,h,fun _ _ => rfl⟩
  next ne =>
    have diff := test.trans (show some (decide ((d.rep i).val = (d.rep j).val)) = some false by
      simp [Fin.val_inj,ne])
    have := d.sum_le (d.fixed i) (d.fixed j) ne
    have sub := exec_wordSub (dst := 14) si h.len (by omega : n+d.mass (d.rep i) < 2^w) (by omega)
    rw [Nat.add_sub_cancel_left] at sub
    let u := s.set 14 (.inl (d.mass (d.rep i)))
    have add := exec_wordAdd (x := u) (dst := 14) (a := 14) (b := 13) rfl sj
      (by omega : d.mass (d.rep i)+(n+d.mass (d.rep j)) < 2^w)
    let v := u.set 14 (.inl (d.mass (d.rep i)+(n+d.mass (d.rep j))))
    have tab : Table d p w v := h.keep rfl rfl rfl
    have cmp := wordLt_eval (s := v) (idx := 13) (len := 12)
      (by omega : n+d.mass (d.rep j) < 2^w) (by omega : n+d.mass (d.rep i) < 2^w) sj si
    split
    next le =>
      obtain ⟨t,run,data,rest⟩ := link_spec tab (d.fixed i) (d.fixed j) ne le
        (i := 10) (j := 11) (by decide) ri rj (by simp [v,Data.set]; omega)
      exact ⟨t,⟨10,le_rfl,.branch_neg (n := 8) diff (sub.seq (add.seq (.branch_neg (n := 4)
        (cmp.trans (by simp [Nat.not_lt.mpr le])) run)))⟩,data,rest⟩
    next gt =>
      obtain ⟨t,run,data,rest⟩ := link_spec tab (d.fixed j) (d.fixed i) (Ne.symm ne)
        (Nat.le_of_not_ge gt) (i := 11) (j := 10) (by decide) rj ri (by simp [v,Data.set]; omega)
      exact ⟨t,⟨9,by decide,.branch_neg (n := 7) diff (sub.seq (add.seq (.branch_pos (n := 4)
        (cmp.trans (by simp [Nat.lt_of_not_ge gt])) run)))⟩,data,rest⟩

def unite : Code real 24 := .seq (find 10 12) (.seq (find 11 13) merge)

def unionTime (n : ℕ) := findTime n + (findTime n + 10)

theorem unite_spec (h : Table d p w s) (i j : Fin n)
    (ri : s.regs 10 = .inl i.val) (rj : s.regs 11 = .inl j.val) :
    ∃ t, ExecWithin w unite s t (unionTime n) ∧ Table (d.union i j) p w t ∧
      t.regs 10 = .inl (d.rep i).val ∧ t.regs 11 = .inl (d.rep j).val ∧
      ∀ x, x < p ∨ p+n ≤ x → t.mem x = s.mem x := by
  obtain ⟨u,first,a,x,f⟩ := find_spec (z := 12) (by unfold Slots; decide) i h ri
  have hu := h.keep (f.reg 17 (by decide)) (f.reg 18 (by decide)) f.mem_eq
  obtain ⟨v,second,b,y,g⟩ := find_spec (v := 11) (z := 13) (by unfold Slots; decide)
    j hu ((f.reg 11 (by decide)).trans rj)
  have hv := hu.keep (g.reg 17 (by decide)) (g.reg 18 (by decide)) g.mem_eq
  have left := (g.reg 10 (by decide)).trans a
  obtain ⟨t,last,out,rest⟩ := merge_spec hv i j left b ((g.reg 12 (by decide)).trans x) y
  exact ⟨t,first.seq (second.seq last),out,(Frame.saved last 10 (by decide)).trans left,
    (Frame.saved last 11 (by decide)).trans b,
    fun k hk => (rest k hk).trans (congrFun (g.mem_eq.trans f.mem_eq) _)⟩

end RAMLib.Algebraic.UnionFind

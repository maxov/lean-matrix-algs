import Algorithms.Laplacian.Sampling.Quantile.Bucket.Read

/-! Test the final candidate first. If the sampled interval ends before
the bucket boundary, the forward scan has the cost bounded by skips. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic GraphAlgorithms.Elim.Incidence
noncomputable section

variable {n w p b : ℕ} {s : D} {v : Vec n} {u : Ticket} {i : Fin n}

def base (p n : ℕ) := p+n+1+n+1+n

def endpoints : Block :=
  .seq (.op (.alu .wordAdd 14 ![6,2])) <|
  .seq (.op (.alu .wordAdd 14 ![14,1])) <|
  .seq (.op (.alu .wordAdd 14 ![14,2])) <|
  .seq (.op (.alu .wordAdd 14 ![14,1])) <|
  .seq (.op (.alu .wordAdd 14 ![14,2])) <|
  .seq (.op (.alu .wordAdd 10 ![8,1])) <|
  .seq (loadAt 9 9 14 10) <|
  .seq (loadAt 8 12 14 8) (.op (.alu .mul 13 ![13,7]))

def checkWith (search : Block) : Block :=
  .seq (.op (.alu .wordSub 11 ![9,1])) <|
  .seq (loadAt 12 12 6 11)
    (.branch (.test .lt ![13,12]) search (.op (.copy 8 9)))

def weightedWith (search : Block) : Block := .seq endpoints
  (.branch (belowLength 0 9) (checkWith search) (.op (.copy 8 9)))

def weighted := weightedWith seek

/-- The boundary test may bypass the search entirely. In the other
branch the starting point is at most `skips` indices from the answer. -/
def Search (w p : ℕ) (search : Block) (v : Vec n) (u : Ticket) (i : Fin n) (fee : ℕ) :=
  ∀ (s : D) (l : ℕ), Bounds s n → s.regs 6 = .inl p → Holds s p (cdf v) →
    s.regs 13 = .inr (u.val*cum v n) → s.regs 8 = .inl l → l ≤ i.val →
    i.val-l ≤ skips v i → ∃ t, ExecWithin w search s t (fee+10) ∧ t.regs 8 = .inl i.val

private theorem endpoints_spec (h : Bounds s n) (ptr : s.regs 6 = .inl p)
    (table : Table v (base p n) s) (total : s.regs 7 = .inr (cum v n))
    (idx : s.regs 8 = .inl b) (hb : b < n) (ticket : s.regs 13 = .inr u.val)
    (fit : p+4*n+3 < 2^w) :
    ∃ t, Exec w endpoints s t 11 ∧ t.regs 8 = .inl (start v b) ∧
      t.regs 9 = .inl (start v (b+1)) ∧ t.regs 13 = .inr (u.val * cum v n) := by
  have le := start_le v b
  have hi := start_le v (b+1)
  have room : base p n + n < 2^w := by unfold base; omega
  refine ⟨_,thenDo 10 (exec_wordAdd ptr h.len (by omega)) <|
    thenDo 9 (exec_wordAdd (u := p+n) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := p+n+1) (v := n) rfl (by exact h.len) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := p+n+1+n) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := p+n+1+n+1) (v := n) rfl (by exact h.len) (by omega)) <|
    thenDo 5 (exec_wordAdd (u := b) (v := 1) (by exact idx) (by exact h.one) (by omega)) <|
    thenDo 3 (exec_loadWordAt (a := base p n) (i := b+1) (j := start v (b+1)) rfl rfl
      (by omega) (by omega) (by exact table _ hb)) <|
    thenDo 1 (exec_loadWordAt (a := base p n) (i := b) (j := start v b) rfl (by exact idx)
      (by omega) (by omega) (by exact table _ hb.le))
      (exec_mul (x := u.val) (y := cum v n) (by exact ticket) (by exact total)),rfl,rfl,rfl⟩

private theorem check_spec {search : Block} {fee : ℕ}
    (ok : Search w p search v u i fee) (h : Bounds s n) (ptr : s.regs 6 = .inl p)
    (keys : Holds s p (cdf v)) (target : s.regs 13 = .inr (u.val*cum v n))
    (left : s.regs 8 = .inl (start v b)) (right : s.regs 9 = .inl (start v (b+1)))
    (fit : p+n < 2^w) (pos : ∀ j, 0 < v j) (bin : InBin v u.val i)
    (nz : 0 < start v (b+1)) (lo : start v b ≤ i.val) (hi : i.val ≤ start v (b+1))
    (cost : i.val < start v (b+1) → i.val - start v b ≤ skips v i) :
    ∃ t, ExecWithin w (checkWith search) s t (fee+15) ∧ t.regs 8 = .inl i.val := by
  let a := start v (b+1)
  have le : a ≤ n := start_le _ _
  change 0 < a at nz
  change i.val ≤ a at hi
  let j : Fin n := ⟨a-1,by omega⟩
  let d := s.set 11 (.inl (a-1))
  let e := d.set 12 (.inr (cdf v j))
  have sub := exec_wordSub (dst := 11) right h.one (by omega : a < 2^w) nz
  have get : Exec w (loadAt 12 12 6 11) d e 2 := by
    simpa [e,Data.set] using exec_loadFieldAt (s := d) (dst := 12) (tmp := 12)
      (base := 6) (index := 11) (a := p) (i := j.val) ptr rfl
      (by omega : p+j.val < 2^w) (keys j)
  have cmp := lt_eval (s := e) (a := 13) (b := 12) (x := u.val*cum v n) (y := cdf v j)
    w target rfl
  have iff : u.val*cum v n < cdf v j ↔ i.val < a := (cut v pos bin j.val).trans
    (by change i.val ≤ a-1 ↔ _; omega)
  by_cases lt : i.val < a
  · obtain ⟨t,run,out⟩ := ok e _ ⟨h.one,h.len⟩ ptr keys target left lo (cost lt)
    rw [show fee+15 = 1+(2+(fee+11+1)) by omega]
    exact ⟨_,sub.within.seq (get.within.seq (.branch_pos
      (cmp.trans (by simp only [decide_eq_true (iff.mpr lt)])) (run.mono (by omega)))),out⟩
  have same : a = i.val := by omega
  have mv := exec_copy (dst := 8) (s := e) (a := 9) (n := a) right (by omega : a < 2^w)
  rw [show fee+15 = 1+(2+(fee+10+2)) by omega]
  exact ⟨_,sub.within.seq (get.within.seq (.branch_neg
    (cmp.trans (by simp only [decide_eq_false (mt iff.mp lt)])) (mv.within.mono (by omega)))),
    congrArg Sum.inl same⟩

theorem weighted_with {search : Block} {fee : ℕ}
    (ok : Search w p search v u i fee) (h : Bounds s n) (zero : s.regs 0 = .inl 0) (ptr : s.regs 6 = .inl p)
    (keys : Holds s p (cdf v)) (table : Table v (base p n) s)
    (total : s.regs 7 = .inr (cum v n)) (idx : s.regs 8 = .inl (bucket u n))
    (ticket : s.regs 13 = .inr u.val) (pos : ∀ j, 0 < v j) (bin : InBin v u.val i)
    (fit : p+4*n+3 < 2^w) :
    ∃ t, ExecWithin w (weightedWith search) s t (fee+27) ∧ t.regs 8 = .inl i.val := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have nn := mul_nonneg u.property.1 (Nat.cast_nonneg (α := ℝ) n)
  have small : bucket u n < n := (Nat.floor_lt nn).mpr (mul_lt_of_lt_one_left
    (by positivity) u.property.2)
  obtain ⟨lo,hi,cost⟩ := Quantile.locate v pos (b := bucket u n) bin
    (Nat.floor_le nn) (Nat.lt_floor_add_one _)
  obtain ⟨d,run,l,r,target⟩ := endpoints_spec h ptr table total idx small ticket fit
  have fr := Frame.scratch run.within {8,9,10,12,13,14} (by decide)
  have le := start_le v (bucket u n+1)
  have cmp := wordLt_eval (Nat.two_pow_pos w) (by omega : start v (bucket u n+1) < 2^w)
    ((fr.reg 0 (by decide)).trans zero) r
  rw [show fee+27 = 11+(fee+15+1) by omega]
  by_cases nz : 0 < start v (bucket u n+1)
  · obtain ⟨t,body,out⟩ := check_spec (s := d) ok
      ⟨(fr.reg 1 (by decide)).trans h.one,(fr.reg 2 (by decide)).trans h.len⟩
      ((fr.reg 6 (by decide)).trans ptr) (fun j => (congrFun fr.mem_eq _).trans (keys j))
      target l r (by omega) pos bin nz lo hi cost
    exact ⟨_,run.within.seq (.branch_pos (cmp.trans (by simp [nz])) body),out⟩
  have mv := exec_copy (dst := 8) r (by omega : start v (bucket u n+1) < 2^w)
  rw [show fee+15+1 = fee+14+2 by omega]
  exact ⟨_,run.within.seq (.branch_neg (cmp.trans (by simp [nz])) (mv.within.mono (by omega))),
    congrArg Sum.inl (by omega : start v (bucket u n+1) = i.val)⟩

theorem weighted_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0) (ptr : s.regs 6 = .inl p)
    (keys : Holds s p (cdf v)) (table : Table v (base p n) s)
    (total : s.regs 7 = .inr (cum v n)) (idx : s.regs 8 = .inl (bucket u n))
    (ticket : s.regs 13 = .inr u.val) (pos : ∀ j, 0 < v j) (bin : InBin v u.val i)
    (fit : p+4*n+3 < 2^w) :
    ∃ t, ExecWithin w weighted s t (7*skips v i+27) ∧ t.regs 8 = .inl i.val := by
  apply weighted_with _ h zero ptr keys table total idx ticket pos bin fit
  intro y l hy base mem key left lo cost
  obtain ⟨t,run,out,_⟩ := seek_spec (w := w) (v := v) hy base mem key left
    (by omega) lo i.isLt (fun k => cut v pos bin k.val)
  exact ⟨_,run.mono (by omega),out⟩

end
end GraphAlgorithms.Quantile.Machine.Bucket

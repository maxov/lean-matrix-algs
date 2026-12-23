module
public import Algorithms.Machine.Record.Gather
public import Algorithms.Machine.Record.Prefix
public import Algorithms.Machine.Algebraic.Array

/-! Append three resident columns as consecutive triples. The columns may
alias each other. All input cells precede the output region. -/
@[expose] public section
namespace RAMLib.Algebraic.Record.Prefix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {w lo hi n a b c : ℕ} {s : Data (model K less) 7}

def fetch (p : ℕ) (j : Fin 7) : Code (model K less) 7 :=
  .seq (.op (.const j (.word p))) (loadAt j j j 3)

theorem fetch_spec {i : ℕ} {v : ℕ ⊕ K} {j : Fin 7}
    (ne : j ≠ 3) (idx : s.regs 3 = .inl i) (cell : s.mem (a+i) = v)
    (fit : a+i < 2^w) (valid : admissible w v = true) :
    Exec w (fetch a j) s (((s.set j (.inl a)).set j (.inl (a+i))).set j v) 3 := by
  subst v
  exact (exec_word (by omega : a < 2^w)).seq (exec_loadAt (base := j) (index := 3)
    (by simp [Data.set]) (by simp [Data.set,Ne.symm ne,idx]) fit valid)

def triple (a b c : ℕ) : Code (model K less) 7 :=
  .seq (fetch a 0) <| .seq (fetch b 5) <| .seq (fetch c 6) (.op (.alu .wordAdd 3 ![3,1]))

def interleave (n a b c : ℕ) : Code (model K less) 7 :=
  .seq (.op (.const 2 (.word n))) (gather 3 2 4 1 [0,5,6] (triple a b c) (belowLength 3 3))

theorem interleave_spec {x y z : Fin n → ℕ ⊕ K}
    (wide : hi < 2^w) (room : lo ≤ hi) (ha : a+n ≤ lo) (hb : b+n ≤ lo) (hc : c+n ≤ lo)
    (left : ∀ i, s.mem (a+i.val) = x i) (mid : ∀ i, s.mem (b+i.val) = y i)
    (right : ∀ i, s.mem (c+i.val) = z i) (valid : ∀ i, Valid w [x i,y i,z i]) :
    Writes s w lo hi (interleave n a b c)
      ((List.finRange n).flatMap fun i => [x i,y i,z i]) (20*n+4) := by
  let I (d : Data (model K less) 7) := Source s lo d ∧ d.regs 2 = .inl n
  have fit : n < 2^w := by omega
  have pass := gather_spec (idx := 3) (len := 2) (ptr := 4) (one := 1) (b := 10)
    (is := [0,5,6]) (body := triple a b c) (drop := belowLength 3 3)
    (fun _ => true) (fun i => [x i,y i,z i]) (fun _ => rfl) (fun i _ => valid i)
    (by decide) (by decide) (by decide) fit wide (lo := lo) I [1,2]
    (fun _ h => ⟨h.2,h.1.one⟩) (by decide) (by decide) (by rfl) (by
      intro d t h keep mem
      exact ⟨⟨(keep 1 (by decide)).trans h.1.one,fun j hj =>
        (mem j (.inl hj)).trans (h.1.low j hj)⟩,(keep 2 (by decide)).trans h.2⟩) (by
      intro i d h idx
      have A := fetch_spec (j := 0) (by decide) idx
        ((h.1.low (a+i.val) (by omega)).trans (left i)) (by omega : a+i.val < 2^w)
        (valid i _ (by simp))
      let u := ((d.set 0 (.inl a)).set 0 (.inl (a+i.val))).set 0 (x i)
      have B := fetch_spec (s := u) (j := 5) (by decide) idx
        ((h.1.low (b+i.val) (by omega)).trans (mid i)) (by omega : b+i.val < 2^w)
        (valid i _ (by simp))
      let v := ((u.set 5 (.inl b)).set 5 (.inl (b+i.val))).set 5 (y i)
      have C := fetch_spec (s := v) (j := 6) (by decide) idx
        ((h.1.low (c+i.val) (by omega)).trans (right i)) (by omega : c+i.val < 2^w)
        (valid i _ (by simp))
      let t := ((v.set 6 (.inl c)).set 6 (.inl (c+i.val))).set 6 (z i)
      have next : i.val+1 < 2^w := by omega
      have inc := exec_wordAdd (x := t) (dst := 3) (a := 3) (b := 1) idx h.1.one next
      refine ⟨_,(A.seq (B.seq (C.seq inc))).within,rfl,rfl,?_,fun _ => rfl⟩
      simpa using wordLt_eval (s := t.set 3 (.inl (i.val+1))) (idx := 3) (len := 3) next next rfl rfl)
  simp only [List.filter_true] at pass
  intro q d low space h ptr
  obtain ⟨t,run,inv,cur,out,fr⟩ := pass q (d.set 2 (.inl n)) low space
    ⟨⟨h.one,h.low⟩,rfl⟩ ptr
  exact ⟨t,((exec_word fit).within.seq run).mono (by simp; omega),inv.1,cur,out,fr⟩

end RAMLib.Algebraic.Record.Prefix

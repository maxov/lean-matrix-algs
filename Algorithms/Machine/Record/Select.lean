module

public import Algorithms.Machine.Record.Build

/-! Stable selection. A producer reads one item and advances the index.
A test then decides whether to copy its fields to the output stream. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p b n : ℕ} {s : Data (model K less) r} {ptr one idx len : Fin r}
    {is : List (Fin r)} {body : Code (model K less) r} {drop : Cond (model K less) r}

def select (idx len ptr one : Fin r) (is : List (Fin r))
    (body : Code (model K less) r) (drop : Cond (model K less) r) : Code (model K less) r :=
  .loop (belowLength idx len) (.seq body (.branch drop .skip (emit ptr one is)))

theorem select_spec (keep : Fin n → Bool) (f : Fin n → List (ℕ ⊕ K))
    (width : ∀ i, (f i).length = is.length) (valid : ∀ i, keep i → Valid w (f i))
    (sep : one ≠ ptr) (free : ptr ∉ is) (fit : n < 2^w)
    (room : p+((List.finRange n).filter keep).length*is.length < 2^w)
    (I : ℕ → Data (model K less) r → Prop)
    (head : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl n ∧ d.regs one = .inl 1)
    (start : I 0 s) (base : s.regs ptr = .inl p)
    (stable : ∀ i d (e : Data (model K less) r), I i d → (∀ j, j ≠ ptr → e.regs j = d.regs j) →
      (∀ u, u < p ∨ p+((List.finRange n).filter keep).length*is.length ≤ u →
        e.mem u = d.mem u) → I i e)
    (next : ∀ (i : Fin n) d, I i.val d → ∃ e,
      ExecWithin w body d e b ∧ I (i.val+1) e ∧ e.regs ptr = d.regs ptr ∧ e.mem = d.mem ∧
      drop.eval w e = some (!keep i) ∧ (keep i → is.map e.regs = f i)) :
    let xs := (List.finRange n).filter keep
    ∃ t, ExecWithin w (select idx len ptr one is body drop) s t (n*(b+(2*is.length+2)+2)+2) ∧
      I n t ∧ t.regs ptr = .inl (p+xs.length*is.length) ∧ OutputsSlice t.mem p (xs.flatMap f) ∧
      ∀ u, u < p ∨ p+xs.length*is.length ≤ u → t.mem u = s.mem u := by
  intro xs
  let g := fun i => if keep i then f i else []
  have agree (l : List (Fin n)) : l.flatMap g = (l.filter keep).flatMap f := by
    induction l with
    | nil => rfl
    | cons k l ih => cases h : keep k <;> simp [g,h,← ih]
  have size : ((List.finRange n).flatMap g).length = xs.length*is.length := by
    rw [agree,cells_length f width]
  have step (i : Fin n) d q (h : I i.val d) (pos : d.regs ptr = .inl q)
      (lo : p ≤ q) (hi : q+(g i).length ≤ p+((List.finRange n).flatMap g).length) :
      ∃ e, ExecWithin w (.seq body (.branch drop .skip (emit ptr one is))) d e (b+(2*is.length+2)) ∧
        I (i.val+1) e ∧ e.regs ptr = .inl (q+(g i).length) ∧ OutputsSlice e.mem q (g i) ∧
        ∀ u, u < q ∨ q+(g i).length ≤ u → e.mem u = d.mem u := by
    obtain ⟨a,run,inv,cur,mem,test,regs⟩ := next i d h
    rw [size] at hi
    change p+xs.length*is.length < 2^w at room
    by_cases take : keep i
    · simp only [g,take,ite_true,width] at hi ⊢
      obtain ⟨e,write,endAt,out,keepRegs,fr⟩ := emit_spec is (cur.trans pos)
        (head _ _ inv).2.2 sep free (by omega) (regs take) (valid i take)
      exact ⟨e,run.seq (.branch_neg (test.trans (by simp [take])) write.within),
        stable _ _ _ inv keepRegs (fun u hu => fr u (by change u < p ∨ p+xs.length*is.length ≤ u at hu; omega)),
        endAt,out.slice,fun u hu => (fr _ hu).trans (congrFun mem _)⟩
    simp only [g,take]
    refine ⟨a,run.seq ?_,inv,cur.trans pos,by simp [OutputsSlice],fun u _ => congrFun mem u⟩
    exact ⟨1,by omega,.branch_pos (n := 0) (test.trans (by simp [take])) .skip⟩
  obtain ⟨t,run,inv,cur,data,rest⟩ := appendScan_spec g fit I
    (fun i d h => ⟨(head i d h).1,(head i d h).2.1⟩) start base step
  rw [size] at cur rest
  rw [agree] at data
  exact ⟨t,run,inv,cur,data,rest⟩

end RAMLib.Algebraic.Record

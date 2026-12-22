module
public import Algorithms.Machine.Record.Fold
public import Algorithms.Machine.Algebraic.Vector
public import Mathlib.Data.List.FinRange

/-! Write a fixed-width record per index. The producer advances its
counter and supplies the fields in registers. This rule accounts for
the cursor, the written prefix and the memory frame. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p b n : ℕ} {s : Data (model K less) r} {ptr one idx len : Fin r}
    {is : List (Fin r)} {body : Code (model K less) r}

theorem Packed.slice {vs : List (ℕ ⊕ K)} (h : Packed s p vs) : OutputsSlice s.mem p vs := by
  induction vs generalizing p with
  | nil => simp [OutputsSlice]
  | cons v vs ih => exact outputsSlice_cons.mpr ⟨h.1,ih h.2⟩

def tabulate (idx len ptr one : Fin r) (is : List (Fin r))
    (body : Code (model K less) r) : Code (model K less) r :=
  .loop (belowLength idx len) (.seq body (emit ptr one is))

/-- Concatenate variable-length outputs of a counted scan. The per-step
proof only sees the next free address and its own write interval. -/
theorem appendScan_spec (f : Fin n → List (ℕ ⊕ K)) (fit : n < 2^w)
    (I : ℕ → Data (model K less) r → Prop)
    (head : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl n)
    (start : I 0 s) (base : s.regs ptr = .inl p)
    (next : ∀ (i : Fin n) d q, I i.val d → d.regs ptr = .inl q →
      p ≤ q → q+(f i).length ≤ p+((List.finRange n).flatMap f).length → ∃ e,
      ExecWithin w body d e b ∧ I (i.val+1) e ∧ e.regs ptr = .inl (q+(f i).length) ∧
      OutputsSlice e.mem q (f i) ∧ ∀ u, u < q ∨ q+(f i).length ≤ u → e.mem u = d.mem u) :
    let xs := (List.finRange n).flatMap f
    ∃ t, ExecWithin w (.loop (belowLength idx len) body) s t (n*(b+2)+2) ∧
      I n t ∧ t.regs ptr = .inl (p+xs.length) ∧ OutputsSlice t.mem p xs ∧
      ∀ u, u < p ∨ p+xs.length ≤ u → t.mem u = s.mem u := by
  intro xs
  let out (i : ℕ) := ((List.finRange n).take i).flatMap f
  let J (i : ℕ) (d : Data (model K less) r) := I i d ∧ d.regs ptr = .inl (p+(out i).length) ∧
    OutputsSlice d.mem p (out i) ∧ ∀ u, u < p ∨ p+xs.length ≤ u → d.mem u = s.mem u
  have init : J 0 s := ⟨start,by simpa [out] using base,by simp [out,OutputsSlice],fun _ _ => rfl⟩
  have step (i d) (h : J i d) (hi : i < n) :
      ∃ e, ExecWithin w body d e b ∧ J (i+1) e := by
    let j : Fin n := ⟨i,hi⟩
    have eq : out (i+1) = out i ++ f j := by
      simp [out,List.take_succ_eq_append_getElem (show i < (List.finRange n).length by simpa),j]
    have le : (out (i+1)).length ≤ xs.length :=
      ((List.take_prefix _ _).flatMap f).length_le
    rw [eq,List.length_append] at le
    obtain ⟨e,run,inv,cur,data,fr⟩ := next j d _ h.1 h.2.1 (Nat.le_add_right ..) (by
      change p+(out i).length+(f j).length ≤ p+xs.length; omega)
    refine ⟨e,run,inv,by rw [eq,List.length_append,← Nat.add_assoc]; exact cur,?_,
      fun u hu => (fr u (by omega)).trans (h.2.2.2 _ hu)⟩
    rw [eq]
    exact joinSlices (keepSlice h.2.2.1 (fun u _ hu => fr _ (.inl hu))) data
  obtain ⟨t,run,inv,cur,data,rest⟩ := scan idx len fit J (fun i d h => head i d h.1) init step
  have eq : out n = xs := by simp [out,xs,List.take_of_length_le (show (List.finRange n).length ≤ n by simp)]
  rw [eq] at cur data
  exact ⟨t,run,inv,cur,data,rest⟩

theorem tabulate_spec (f : Fin n → List (ℕ ⊕ K)) (width : ∀ i, (f i).length = is.length)
    (valid : ∀ i, Valid w (f i)) (sep : one ≠ ptr) (free : ptr ∉ is)
    (fit : n < 2^w) (room : p+n*is.length < 2^w)
    (I : ℕ → Data (model K less) r → Prop)
    (head : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl n ∧ d.regs one = .inl 1)
    (start : I 0 s) (base : s.regs ptr = .inl p)
    (stable : ∀ i d (e : Data (model K less) r), I i d → (∀ j, j ≠ ptr → e.regs j = d.regs j) →
      (∀ u, u < p ∨ p+n*is.length ≤ u → e.mem u = d.mem u) → I i e)
    (next : ∀ (i : Fin n) d, I i.val d → ∃ e,
      ExecWithin w body d e b ∧ I (i.val+1) e ∧ e.regs ptr = d.regs ptr ∧
      e.mem = d.mem ∧ is.map e.regs = f i) :
    ∃ t, ExecWithin w (tabulate idx len ptr one is body) s t (n*(b+2*is.length+2)+2) ∧
      I n t ∧ OutputsSlice t.mem p ((List.finRange n).flatMap f) ∧
      ∀ u, u < p ∨ p+n*is.length ≤ u → t.mem u = s.mem u := by
  have length : ((List.finRange n).flatMap f).length = n*is.length := by
    rw [cells_length f width,List.length_finRange]
  have step (i : Fin n) d q (h : I i.val d) (pos : d.regs ptr = .inl q)
      (lo : p ≤ q) (hi : q+(f i).length ≤ p+((List.finRange n).flatMap f).length) :
      ∃ e, ExecWithin w (.seq body (emit ptr one is)) d e (b+2*is.length) ∧
        I (i.val+1) e ∧ e.regs ptr = .inl (q+(f i).length) ∧ OutputsSlice e.mem q (f i) ∧
        ∀ u, u < q ∨ q+(f i).length ≤ u → e.mem u = d.mem u := by
    obtain ⟨a,run,inv,cur,mem,regs⟩ := next i d h
    rw [width,length] at hi
    obtain ⟨e,write,endAt,recOut,keep,fr⟩ := emit_spec is (cur.trans pos)
      (head _ _ inv).2.2 sep free (by omega) regs (valid i)
    rw [width]
    exact ⟨e,run.seq write.within,stable _ _ _ inv keep (fun u hu => fr u (by omega)),
      endAt,recOut.slice,fun u hu => (fr _ hu).trans (congrFun mem _)⟩
  obtain ⟨t,run,inv,_,data,rest⟩ := appendScan_spec f fit I
    (fun i d h => ⟨(head i d h).1,(head i d h).2.1⟩) start base step
  rw [length] at rest
  exact ⟨t,run,inv,data,rest⟩

end RAMLib.Algebraic.Record

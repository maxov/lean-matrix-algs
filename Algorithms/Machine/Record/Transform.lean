module
public import Algorithms.Machine.Record.FixedFold

/-! Scan consecutive nonempty records and append a variable-length
output for each. The two streams may be in either order in memory. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p q b stop : ℕ} {s : Data (model K less) r} {src last dst : Fin r}
    {α : Type*} {xs : List α} {body : Code (model K less) r}

theorem transformCost_spec (cost : α → ℕ) (read write : α → List (ℕ ⊕ K)) (pos : ∀ x, 0 < (read x).length)
    (I : Data (model K less) r → Prop)
    (step : ∀ x ∈ xs, ∀ i j d, I d → d.regs src = .inl i → d.regs last = .inl stop →
      d.regs dst = .inl j → q ≤ j → i+(read x).length ≤ stop → j+(write x).length < 2^w →
      (i+(read x).length ≤ j ∨ j+(write x).length ≤ i) →
      OutputsSlice d.mem i (read x) →
      ∃ e, ExecWithin w body d e (cost x) ∧ I e ∧ e.regs src = .inl (i+(read x).length) ∧
        e.regs last = .inl stop ∧ e.regs dst = .inl (j+(write x).length) ∧
        OutputsSlice e.mem j (write x) ∧
        ∀ u, u < j ∨ j+(write x).length ≤ u → e.mem u = d.mem u)
    (fit : stop < 2^w) (room : q+(xs.flatMap write).length < 2^w)
    (endAt : p+(xs.flatMap read).length = stop)
    (apart : stop ≤ q ∨ q+(xs.flatMap write).length ≤ p)
    (start : I s) (cur : s.regs src = .inl p) (fin : s.regs last = .inl stop)
    (dest : s.regs dst = .inl q) (data : OutputsSlice s.mem p (xs.flatMap read)) :
    ∃ t, ExecWithin w (.loop (belowLength src last) body) s t ((xs.map fun x => cost x+2).sum+2) ∧ I t ∧
      t.regs src = .inl stop ∧ t.regs last = .inl stop ∧
      t.regs dst = .inl (q+(xs.flatMap write).length) ∧
      OutputsSlice t.mem q (xs.flatMap write) ∧
      ∀ u, u < q ∨ q+(xs.flatMap write).length ≤ u → t.mem u = s.mem u := by
  induction xs generalizing s p q with
  | nil =>
    simp only [List.flatMap_nil,List.length_nil,Nat.add_zero] at endAt ⊢
    subst p
    exact ⟨s,(Cslib.Program.Exec.loop_exit ((wordLt_eval fit fit cur fin).trans (by simp))).within,
      start,cur,fin,dest,by simp [OutputsSlice],fun _ _ => rfl⟩
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,← Nat.add_assoc] at room endAt apart data ⊢
    obtain ⟨head,tail⟩ := splitCells data
    obtain ⟨d,run,inv,cur',fin',dest',chunk,fr⟩ := step x List.mem_cons_self p q s start cur fin dest le_rfl
      (by omega) (by omega) (by omega) head
    obtain ⟨t,rest,ok,done,limit,out,suffix,keep⟩ :=
      ih (fun y m i j d h f g u le => step y (List.mem_cons_of_mem x m) i j d h f g u (by omega))
        room endAt (by omega) inv cur' fin' dest' (keepSlice tail (fun j lo hi => fr j (by omega)))
    have lt : p < stop := by have := pos x; omega
    have go := Cslib.Program.ExecWithin.loop_iter
      ((wordLt_eval (lt.trans fit) fit cur fin).trans (congrArg some (decide_eq_true lt))) run rest
    exact ⟨t,go.mono (by rw [List.map_cons,List.sum_cons]; omega),ok,done,limit,out,
      joinSlices (keepSlice chunk (fun j _ hi => keep j (.inl hi))) suffix,
      fun j hj => (keep j (by omega)).trans (fr j (by omega))⟩

theorem transform_spec (read write : α → List (ℕ ⊕ K)) (pos : ∀ x, 0 < (read x).length)
    (I : Data (model K less) r → Prop)
    (step : ∀ x i j d, I d → d.regs src = .inl i → d.regs last = .inl stop →
      d.regs dst = .inl j → i+(read x).length ≤ stop → j+(write x).length < 2^w →
      (i+(read x).length ≤ j ∨ j+(write x).length ≤ i) →
      OutputsSlice d.mem i (read x) →
      ∃ e, ExecWithin w body d e b ∧ I e ∧ e.regs src = .inl (i+(read x).length) ∧
        e.regs last = .inl stop ∧ e.regs dst = .inl (j+(write x).length) ∧
        OutputsSlice e.mem j (write x) ∧
        ∀ u, u < j ∨ j+(write x).length ≤ u → e.mem u = d.mem u)
    (fit : stop < 2^w) (room : q+(xs.flatMap write).length < 2^w)
    (endAt : p+(xs.flatMap read).length = stop)
    (apart : stop ≤ q ∨ q+(xs.flatMap write).length ≤ p)
    (start : I s) (cur : s.regs src = .inl p) (fin : s.regs last = .inl stop)
    (dest : s.regs dst = .inl q) (data : OutputsSlice s.mem p (xs.flatMap read)) :
    ∃ t, ExecWithin w (.loop (belowLength src last) body) s t (xs.length*(b+2)+2) ∧ I t ∧
      t.regs src = .inl stop ∧ t.regs last = .inl stop ∧
      t.regs dst = .inl (q+(xs.flatMap write).length) ∧
      OutputsSlice t.mem q (xs.flatMap write) ∧
      ∀ u, u < q ∨ q+(xs.flatMap write).length ≤ u → t.mem u = s.mem u := by
  have h := transformCost_spec (body := body) (fun _ => b) read write pos I (fun x _ i j d h f g u _ => step x i j d h f g u) fit room endAt
    apart start cur fin dest data
  rwa [sum_fixed] at h

end RAMLib.Algebraic.Record

module
public import Algorithms.Machine.Traversal.LinkTable
public import Algorithms.Machine.Record.Fold

/-! Build all linked lists in one forward scan, preserving memory outside the directory and node regions. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.LinkTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {V α : Type} [DecidableEq V] [DecidableEq α] {w lo mid hi p : ℕ}
    {s t : Data real 24} {key : α → V} {dir : V → ℕ} {slot : α → ℕ}
    {fields : α → List (ℕ ⊕ ℝ)} {xs : List α} {x : α}

def stream (key : α → V) (dir : V → ℕ) (slot : α → ℕ) (fields : α → List (ℕ ⊕ ℝ))
    (xs : List α) := xs.reverse.flatMap (entry key dir slot fields)

def work : Set (Fin 24) := {17,13,14,16,8,9,10,11}

def scan : Code real 24 := Record.collect 19 1 20 regs add

omit [DecidableEq V] [DecidableEq α] in
theorem stream_length (size : ∀ x, (fields x).length = 5) (xs : List α) :
    (stream key dir slot fields xs).length = xs.length*7 := by
  rw [stream,Record.cells_length _ (n := 7) (fun _ => by simp [entry,size]),List.length_reverse]

theorem scan_spec (space : Space w lo mid hi dir slot fields) (nd : xs.Nodup)
    (heads : ∀ v, s.mem (dir v) = .inl 1) (one : s.regs 1 = .inl 1)
    (start : s.regs 19 = .inl p) (stop : s.regs 20 = .inl (p+(stream key dir slot fields xs).length))
    (sep : hi ≤ p) (room : p+(stream key dir slot fields xs).length < 2^w)
    (input : OutputsSlice s.mem p (stream key dir slot fields xs)) :
    ∃ t, ExecWithin w scan s t (xs.length*30+2) ∧ Holds key dir slot fields xs t ∧
      Frame (M := real) (insert 19 work) (writes dir slot) s t := by
  obtain ⟨t,run,out,_,fr⟩ := Record.collect_spec (xs := xs) (enc := entry key dir slot fields)
    (R := work) (W := writes dir slot) (body := add) (b := 14) (is := regs)
    (Holds key dir slot fields) (fun _ => by simp [entry,space.size]; rfl)
    (by decide) (space.entry key) (by decide)
    (by simp [work,regs]) (by unfold work; decide) (fun _ h => (space.range h).2.trans_le sep)
    (fun _ _ _ h e => h.keep e.mem_eq)
    (by
      intro x ys u suf h inc vals
      obtain ⟨v,ex,next,e⟩ := h.add space (suf.nodup nd) inc vals
      exact ⟨v,ex.within,next,e.mono (by intro i hi; simp [work] at hi ⊢; tauto) Set.Subset.rfl⟩)
    ⟨heads,by simp⟩ start one stop room input
  exact ⟨t,run,out,fr⟩

end RAMLib.Algebraic.LinkTable

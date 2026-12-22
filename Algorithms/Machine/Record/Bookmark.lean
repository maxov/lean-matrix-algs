module
public import Algorithms.Machine.Record.Writer
public import Algorithms.Machine.Memory.Scratch

/-! Write consecutive variable-length streams and keep their boundary
in a register. A later header can reuse both end pointers. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi p b c : ℕ} {ptr mark : Fin r} {I : Data (model K less) r → Prop}
    {xs ys : List (ℕ ⊕ K)} {f g : Code (model K less) r} {s : Data (model K less) r}

def bookmark (ptr mark : Fin r) (f g : Code (model K less) r) : Code (model K less) r :=
  .seq f (.seq (.op (.copy mark ptr)) g)

theorem Writer.bookmark (h : Writer w ptr lo hi I f xs b) (k : Writer w ptr lo hi I g ys c)
    (ne : ptr ≠ mark) (free : g.ops.all (fun o => decide (Frame.destination o ≠ some mark)))
    (stable : ∀ d i, I d → I (d.set mark (.inl i))) (wide : hi < 2^w)
    (low : lo ≤ p) (room : p+(xs ++ ys).length ≤ hi) (start : I s) (pos : s.regs ptr = .inl p) :
    ∃ t, ExecWithin w (Record.bookmark ptr mark f g) s t (b+(1+c)) ∧ I t ∧
      t.regs mark = .inl (p+xs.length) ∧ t.regs ptr = .inl (p+(xs ++ ys).length) ∧
      OutputsSlice t.mem p (xs ++ ys) ∧
      ∀ j, j < p ∨ p+(xs ++ ys).length ≤ j → t.mem j = s.mem j := by
  rw [List.length_append,← Nat.add_assoc p] at room ⊢
  obtain ⟨d,run,ok,cur,head,fr⟩ := h p s low (by omega) start pos
  have copy := exec_copy (dst := mark) cur (by omega : p+xs.length < 2^w)
  obtain ⟨t,rest,inv,last,tail,keep⟩ := k _ _ (by omega) room (stable d (p+xs.length) ok)
    (by simp [Data.set,ne,cur])
  exact ⟨t,run.seq (copy.within.seq rest),inv,(Frame.saved rest mark free).trans
    (by simp [Data.set]),last,joinSlices (keepSlice head (fun j _ hj => keep j (.inl hj))) tail,
    fun j hj => (keep j (by omega)).trans (fr j (by omega))⟩

end RAMLib.Algebraic.Record

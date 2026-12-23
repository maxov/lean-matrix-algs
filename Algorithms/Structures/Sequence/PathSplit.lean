module
public import Algorithms.Structures.Sequence.CutRun

/-! Split an optional balanced path at a given rank. Zero is the empty pointer. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def splitPath : Code real 40 :=
  .branch (belowLength 0 15) splitTree
    (.seq (.op (.copy 35 0)) (.op (.copy 36 0)))

/-- Register 15 points to the input, 34 gives the left size, and 24
points to the stack. The resulting roots are returned in 35 and 36.
Both new roots have cleared parent entries. -/
theorem splitPath_spec [DecidableEq α] (ok : Ready w b a g s)
    (held : Held a g s r) (ptr : s.regs 15 = .inl (rootAddr a r)) (pos : s.regs 34 = .inl i)
    (nd : r.keys.Nodup) (len : Sized b r) (atI : i ≤ r.items.length)
    (sp : s.regs 24 = .inl p) (low : limit a b ≤ p) (room : p+4*b < 2^w) :
    ∃ t f, ExecWithin w splitPath s t (800*b^2+4) ∧
      Result w b a f t p (r.divide i) ∧ Effect a b r.keys g f s t p (p+4*b) ∧
      t.regs 39 = s.regs 39 := by
  have zero : s.regs 0 = .inl 0 := ok.init.setup.zero
  have test := wordLt_eval (Nat.two_pow_pos w) (len.addr ok.arena) zero ptr
  cases r with
  | empty =>
    let t := (s.set 35 (.inl 0)).set 36 (.inl 0)
    have run : Exec w splitPath s t 4 := .branch_neg (test.trans (by simp [rootAddr]))
      ((exec_copy zero (Nat.two_pow_pos w)).seq (exec_copy (n := 0) (by exact zero) (Nat.two_pow_pos w)))
    exact ⟨t,g,run.within.mono (by omega),
      ⟨startCall (startCall ok 35 (by decide) (by decide) _) 36 (by decide) (by decide) _,
        trivial,trivial,trivial,trivial,rfl,rfl,sp⟩,.same rfl,rfl⟩
  | full c =>
    have positive := (address_fit ok.arena len.height c.tree).1
    obtain ⟨t,f,⟨n,le,run⟩,out,eff,keep⟩ := splitTree_spec (x := c.tree)
      ok held ptr pos nd len.items atI sp low room
    exact ⟨t,f,⟨n+1,by omega,.branch_pos (test.trans (by simp [rootAddr,positive])) run⟩,out,eff,keep⟩

end RAMLib.Algebraic.PathCut

module
public import Algorithms.Machine.Program.Worklist
public import Algorithms.Machine.Traversal.Records
public import Algorithms.Machine.Algebraic.Scan

/-! Execute a worklist using a contiguous stack. Each iteration loads
the next item into the caller's registers. The handler sees the rest
of the stack and can push any number of children. -/
@[expose] public section
namespace RAMLib.Algebraic.Stack
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p : ℕ} {α β : Type*} {s : Data (model K less) r}

def visit (base ptr one : Fin r) (is : List (Fin r)) (body : Code (model K less) r) : Code (model K less) r :=
  .loop (belowLength base ptr) (.seq (Record.pop ptr one is) body)

theorem visit_spec (work : Worklist α β) (enc : α → List (ℕ ⊕ K))
    (base ptr one : Fin r) (is : List (Fin r)) (body : Code (model K less) r)
    (sep : one ≠ ptr) (free : ptr ∉ is) (fixed : one ∉ is) (nd : is.Nodup) (pos : 0 < is.length)
    (width : ∀ a, (enc a).length = is.length)
    (P : List α → List β → Data (model K less) r → Prop)
    (cost units : α → ℕ) (rate : ℕ)
    (bound : ∀ a, 2*is.length + cost a + 2 ≤ rate * units a)
    (stack : ∀ xs ys d, P xs ys d → Records enc d ptr p xs ∧
      d.regs base = .inl p ∧ d.regs one = .inl 1 ∧ p+(imageOf enc xs).length < 2^w)
    (valid : ∀ a xs ys d, P (a::xs) ys d → Record.Valid w (enc a))
    (run : ∀ a xs ys d u, P (a::xs) ys d → Records enc u ptr p xs → is.map u.regs = enc a →
      Frame (M := model K less) (insert ptr {i | i ∈ is}) ∅ d u →
      ∃ t, ExecWithin w body u t (cost a) ∧
        P ((work.expand a).1 ++ xs) (ys ++ (work.expand a).2) t)
    {x : α} (init : P [x] [] s) :
    let z := work.loop.finish (Worklist.start x)
    ∃ t, ExecWithin w (visit base ptr one is body) s t
        (rate*work.loop.total (Worklist.charge units) (Worklist.start x) + 2) ∧ P z.1 z.2 t := by
  refine work.execute (I := instructionSet (M := model K less) w r)
    (test := belowLength base ptr) (body := .seq (Record.pop ptr one is) body)
    P (fun a => 2*is.length + cost a) units rate bound ?_ ?_ ?_ init
  · intro a xs ys d h
    obtain ⟨st,bot,_,fit⟩ := stack _ _ _ h
    have cmp := wordLt_eval (by omega : p < 2^w) fit bot (records_iff.mp st).1
    exact cmp.trans (by simp [imageOf_cons,width,pos])
  · intro ys d h
    obtain ⟨st,bot,_,fit⟩ := stack _ _ _ h
    have cmp := wordLt_eval (by omega : p < 2^w) fit bot (records_iff.mp st).1
    exact cmp.trans (by simp [imageOf])
  intro a xs ys d h
  obtain ⟨st,_,unit,fit⟩ := stack _ _ _ h
  obtain ⟨u,pop,tail,vals,fr⟩ := st.pop unit sep free fixed nd (width a) fit (valid _ _ _ _ h)
  obtain ⟨t,step,out⟩ := run _ _ _ _ u h tail vals fr
  exact ⟨t,pop.within.seq step,out⟩

end RAMLib.Algebraic.Stack

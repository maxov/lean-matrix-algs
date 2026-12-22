module

public import Algorithms.Machine.Algebraic.Width

/-! A single execution at the logarithmic threshold suffices to certify
a search algorithm whose program reads the standard input directly. -/

public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {r k c : ℕ} {α β : Type*} {p : Code (model K less) r}
  {input : ValueEncoding (model K less) α} {output : ValueEncoding (model K less) β}
  {valid : α → Prop} {R : α → β → Prop} {size T : α → ℕ} {g : ℕ → ℕ} {ret : Fin r}

theorem search_work (hk : 0 < k) (pc : p.size < 2^k) (hc : 0 < c)
    (run : ∀ a, valid a →
      let w := Cslib.WordRAM.logWidth k (size a)
      let s := (State.initList (M := model K less) (r := r) (.inl 0) (input.encode a)).data
      ∃ y t, R a y ∧ ExecWithin w p s t (T a) ∧ slice ret output w y t)
    (bound : ∀ a, valid a → T a + 1 ≤ c * g (size a)) :
    UniformSearchComputableInOLogWord input output valid R size g := by
  let start : Rep (model K less) r α := fun w a s =>
    Cslib.WordRAM.logWidth k (size a) ≤ w ∧
      s = (State.initList (M := model K less) (.inl 0) (input.encode a)).data
  have h : Solves p start (slice ret output) valid R T (fun _ _ => True) := by
    intro a ha
    obtain ⟨y,t,ok,⟨n,le,exec⟩,out⟩ := run a ha
    refine ⟨y,ok,?_⟩
    rintro w _ ⟨hw,rfl⟩
    exact ⟨_,⟨_,le,widen hw exec⟩,slice_widen hw out,trivial⟩
  exact h.work hk pc hc (fun _ _ _ hw _ => ⟨hw,rfl⟩) bound

end RAMLib.Algebraic

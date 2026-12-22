module
public import Algorithms.Machine.Record.Select
public import Algorithms.Machine.Record.Writer
public import Algorithms.Machine.Memory.Protected

/-! Stable indexed selection as a composable writer. A single check
on the body protects its inputs across all loop iterations. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w b n lo hi : ℕ} {ptr one idx len : Fin r}
    {is : List (Fin r)} {body : Code (model K less) r} {drop : Cond (model K less) r}

def gather (idx len ptr one : Fin r) (is : List (Fin r))
    (body : Code (model K less) r) (drop : Cond (model K less) r) : Code (model K less) r :=
  .seq (.op (.const idx (.word 0))) (select idx len ptr one is body drop)

theorem gather_spec (keep : Fin n → Bool) (f : Fin n → List (ℕ ⊕ K))
    (width : ∀ i, (f i).length = is.length) (valid : ∀ i, keep i → Valid w (f i))
    (sep : one ≠ ptr) (diff : idx ≠ ptr) (free : ptr ∉ is)
    (fit : n < 2^w) (wide : hi < 2^w)
    (I : Data (model K less) r → Prop) (live : List (Fin r))
    (head : ∀ s, I s → s.regs len = .inl n ∧ s.regs one = .inl 1)
    (scratch : idx ∉ live) (cursor : ptr ∉ live)
    (check : (ptr::live).all fun i => body.ops.all (fun o => decide (Frame.destination o ≠ some i)))
    (retain : ∀ s t, I s → (∀ i ∈ live, t.regs i = s.regs i) →
      (∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) → I t)
    (next : ∀ (i : Fin n) s, I s → s.regs idx = .inl i.val → ∃ t,
      ExecWithin w body s t b ∧ t.regs idx = .inl (i.val+1) ∧ t.mem = s.mem ∧
      drop.eval w t = some (!keep i) ∧ (keep i → is.map t.regs = f i)) :
    Writer w ptr lo hi I (gather idx len ptr one is body drop)
      (((List.finRange n).filter keep).flatMap f) (1+(n*(b+(2*is.length+2)+2)+2)) := by
  intro p s low room h dest
  rw [cells_length f width] at room ⊢
  have init := exec_word (s := s) (dst := idx) (Nat.two_pow_pos w)
  let d := s.set idx (.inl 0)
  let inv := fun (i : ℕ) (s : Data (model K less) r) => I s ∧ s.regs idx = .inl i
  have start : inv 0 d := by
    refine ⟨retain s d h ?_ (fun _ _ => rfl),by simp [d,Data.set]⟩
    intro i hi
    have ne : i ≠ idx := by rintro rfl; exact scratch hi
    simp [d,Data.set,ne]
  obtain ⟨t,run,ok,cur,out,fr⟩ := select_spec (body := body) (idx := idx) (len := len)
    (drop := drop) (b := b) keep f width valid sep free fit (room.trans_lt wide) inv
    (fun _ _ a => ⟨a.2,head _ a.1⟩) start
    (show d.regs ptr = .inl p by simp [d,Data.set,diff.symm,dest]) (by
      intro i s t a reg mem
      refine ⟨retain s t a.1 ?_ (fun j hj => mem j (by omega)),(reg idx diff).trans a.2⟩
      exact fun j hj => reg j (by rintro rfl; exact cursor hj)) (by
      intro i s a
      obtain ⟨t,go,pos,mem,test,data⟩ := next i s a.1 a.2
      have regs := Frame.savedList go _ check
      exact ⟨t,go,⟨retain s t a.1 (fun j hj => regs j (.tail _ hj))
        (fun j _ => congrFun mem j),pos⟩,regs _ (.head _),mem,test,data⟩)
  exact ⟨t,init.within.seq run,ok.1,cur,out,fr⟩

end RAMLib.Algebraic.Record

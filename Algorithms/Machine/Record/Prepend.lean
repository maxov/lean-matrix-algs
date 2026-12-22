module
public import Algorithms.Machine.Record.Basic

/-! Write a fixed register list immediately before a slice, leaving
the cursor at the new beginning. A stack of records can then be read
in reverse insertion order by a forward scan. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p : ℕ} {s : Data (model K less) r} {ptr one : Fin r}
    {vs tail : List (ℕ ⊕ K)}

def prepend (ptr one : Fin r) : List (Fin r) → Code (model K less) r
  | [] => .skip
  | i::is => .seq (prepend ptr one is) <|
    .seq (.op (.alu .wordSub ptr ![ptr,one])) (.op (.store ptr i))

theorem prepend_spec (is : List (Fin r)) (hp : s.regs ptr = .inl (p+is.length))
    (ho : s.regs one = .inl 1) (sep : one ≠ ptr) (free : ptr ∉ is) (fit : p+is.length < 2^w)
    (regs : is.map s.regs = vs) (valid : Valid w vs)
    (out : OutputsSlice s.mem (p+is.length) tail) :
    ∃ t, Exec w (prepend ptr one is) s t (2*is.length) ∧ t.regs ptr = .inl p ∧
      OutputsSlice t.mem p (vs ++ tail) ∧ Frame (M := model K less) {ptr} (Set.Ico p (p+is.length)) s t := by
  subst vs
  induction is generalizing p with
  | nil => exact ⟨_,.skip,hp,out,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.length_cons,show p+(is.length+1) = p+1+is.length by omega] at hp fit out
    simp only [List.mem_cons,not_or] at free
    obtain ⟨t,run,cur,data,fr⟩ := ih hp free.2 fit out (fun x hx => valid x (.tail _ hx))
    have down := exec_wordSub (dst := ptr) cur ((fr.reg _ sep).trans ho)
      (by omega : p+1 < 2^w) (by omega)
    let u := t.set ptr (.inl p)
    have src : u.regs i = s.regs i := by simp [u,Data.set,(Ne.symm free.1),fr.reg i (Ne.symm free.1)]
    have write := Exec.store (M := model K less) (k := w) (x := u) (addr := ptr) (src := i) (a := p)
      (by simp [model,address,u,Data.set,show p < 2^w by omega])
      (by rw [src]; exact valid _ (.head _))
    rw [List.length_cons,show 2*(is.length+1) = 2*is.length+(1+1) by omega]
    refine ⟨_,run.seq (down.seq write),by simp [Data.write,u,Data.set],?_,?_,?_⟩
    · rw [List.map_cons,List.cons_append,outputsSlice_cons]
      refine ⟨by simp [Data.write,src],?_⟩
      intro j hj
      simpa [Data.write,u,Data.set,show p+1+j ≠ p by omega] using data j hj
    · intro j hj
      change j ≠ ptr at hj
      simp [Data.write,u,Data.set,hj,fr.reg _ hj]
    intro j hj
    simp at hj
    have ne : (j : ℕ) ≠ p := by rintro rfl; have := hj le_rfl; omega
    exact (Function.update_of_ne ne _ _).trans (fr.mem j (by simp; omega))

end RAMLib.Algebraic.Record

module
public import Algorithms.Machine.Record.Basic

/-! Link a fresh record into a directory. A slot holds the previous
head followed by a caller-specified mix of word and field registers. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p q old : ℕ} {s : Data (model K less) r} {ptr one value tmp : Fin r}
    {vs : List (ℕ ⊕ K)}

def link (ptr one value tmp : Fin r) (is : List (Fin r)) : Code (model K less) r :=
  .seq (.op (.load tmp ptr)) <| .seq (.op (.store ptr value))
    (emit value one (tmp::is))

theorem link_advance (is : List (Fin r)) (hp : s.regs ptr = .inl p)
    (inc : s.regs one = .inl 1) (val : s.regs value = .inl q)
    (src : s.mem p = .inl old) (bound : old < 2^w) (lt : p < q) (fit : q+(is.length+1) < 2^w)
    (regs : is.map s.regs = vs) (valid : Valid w vs) (free : (tmp::ptr::one::value::is).Nodup) :
    ∃ t, Exec w (link ptr one value tmp is) s t (1+(1+2*(is.length+1))) ∧
      t.regs value = .inl (q+(is.length+1)) ∧ t.mem p = .inl q ∧ Packed t q (.inl old::vs) ∧
      Frame (M := model K less) {tmp,value} (insert p (Set.Ico q (q+(is.length+1)))) s t := by
  have load := exec_read (dst := tmp) hp src (by omega : p < 2^w) (decide_eq_true bound)
  let m := s.set tmp (.inl old)
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  have addr : m.regs ptr = .inl p := by simp [m,Data.set,Ne.symm free.1.1,hp]
  have slot : m.regs value = .inl q := by simp [m,Data.set,Ne.symm free.1.2.2.1,val]
  have store := Exec.store (k := w) (x := m) (addr := ptr) (src := value) (a := p)
    (by simp [model,address,addr,show p < 2^w by omega])
    (by rw [slot]; exact decide_eq_true (show q < 2^w by omega))
  let z := m.write p (m.regs value)
  have same (j) (ne : j ≠ tmp) : z.regs j = s.regs j := by simp [z,Data.write,m,Data.set,ne]
  have values : (tmp::is).map z.regs = .inl old :: vs := by
    rw [List.map_cons,← regs]
    congr 1
    · simp [z,Data.write,m,Data.set]
    exact List.map_congr_left (fun j hj => same j (by rintro rfl; exact free.1.2.2.2 hj))
  obtain ⟨t,e,last,data,keep,mem⟩ := emit_spec (w := w) (tmp::is)
    (show z.regs value = .inl q from slot)
    ((same one (Ne.symm free.1.2.1)).trans inc) free.2.2.1.1
    (by simp [Ne.symm free.1.2.2.1,free.2.2.2.1]) fit values (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact decide_eq_true bound
      exact valid x hx)
  refine ⟨t,load.seq (store.seq e),last,?_,data,?_,?_⟩
  · rw [mem _ (.inl lt)]
    simp [z,Data.write,slot]
  · intro i hi
    simp at hi
    exact (keep i hi.2).trans (same i hi.1)
  intro i hi
  simp at hi
  exact (mem i (by rw [List.length_cons]; omega)).trans (Function.update_of_ne hi.1 _ _)

theorem link_spec (is : List (Fin r)) (hp : s.regs ptr = .inl p)
    (inc : s.regs one = .inl 1) (val : s.regs value = .inl q)
    (src : s.mem p = .inl old) (bound : old < 2^w) (lt : p < q) (fit : q+(is.length+1) < 2^w)
    (regs : is.map s.regs = vs) (valid : Valid w vs) (free : (tmp::ptr::one::value::is).Nodup) :
    ∃ t, Exec w (link ptr one value tmp is) s t (1+(1+2*(is.length+1))) ∧
      t.mem p = .inl q ∧ Packed t q (.inl old::vs) ∧
      Frame (M := model K less) {tmp,value} (insert p (Set.Ico q (q+(is.length+1)))) s t := by
  obtain ⟨t,go,_,out⟩ := link_advance is hp inc val src bound lt fit regs valid free
  exact ⟨t,go,out⟩

end RAMLib.Algebraic.Record

module
public import Algorithms.Machine.Record.Basic

/-! A fixed register header after variable-length input data. The first
word points to the header. Loading it restores the original cell zero,
so subroutines can use the input data at their usual addresses. -/
@[expose] public section
namespace RAMLib.Algebraic.Header
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p : ℕ} {zero one ptr save : Fin r} {is : List (Fin r)}
    {mem : ℕ → ℕ ⊕ K} {args tail : List (ℕ ⊕ K)}

def encode (mem : ℕ → ℕ ⊕ K) (p : ℕ) (args tail : List (ℕ ⊕ K)) :=
  .inl p :: (List.ofFn (fun i : Fin (p-1) => mem (i.val+1)) ++ (mem 0 :: (args ++ tail)))

def entry (r : ℕ) (mem : ℕ → ℕ ⊕ K) (p : ℕ) (args tail : List (ℕ ⊕ K)) :
    State (model K less) r :=
  .initList (.inl 0) (encode mem p args tail)

theorem data_at (pos : 0 < p) {j : ℕ} (hj : 0 < j) (lt : j < p) :
    (entry (less := less) r mem p args tail).data.mem j = mem j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have ix : i < (List.ofFn (fun u : Fin (p-1) => mem (u.val+1))).length := by
    rw [List.length_ofFn]; omega
  have len : i+1 < (encode mem p args tail).length := by simp [encode]; omega
  change ((encode mem p args tail)[i+1]?).getD (.inl 0) = _
  rw [List.getElem?_eq_getElem len,Option.getD_some]; simp only [encode]
  rw [List.getElem_cons_succ,
    List.getElem_append_left ix,List.getElem_ofFn]

theorem suffix (pos : 0 < p) : OutputsSlice
    (entry (less := less) r mem p args tail).data.mem p (mem 0 :: (args ++ tail)) := by
  intro j hj
  have len : p+j < (encode mem p args tail).length := by
    simp only [encode,List.length_cons,List.length_append,List.length_ofFn] at hj ⊢
    omega
  change ((encode mem p args tail)[p+j]?).getD (.inl 0) = _
  rw [show p+j = p-1+j+1 by omega] at len ⊢
  rw [List.getElem?_eq_getElem len,Option.getD_some]
  simp only [encode,List.getElem_cons_succ,List.getElem_append_right (by simp : (List.ofFn (fun i : Fin (p-1) => mem (i.val+1))).length ≤ p-1+j),List.length_ofFn,Nat.add_sub_cancel_left]

def load (zero one ptr save : Fin r) (is : List (Fin r)) : Code (model K less) r :=
  .seq (.op (.const one (.word 1))) <|
  .seq (.op (.load ptr zero)) <|
  .seq (Record.read ptr one (save::is)) (.op (.store zero save))

structure Resident (zero : Fin r) (mem : ℕ → ℕ ⊕ K) (p : ℕ) (args tail : List (ℕ ⊕ K))
    (s : Data (model K less) r) : Prop where
  zeroReg : s.regs zero = .inl 0
  pointer : s.mem 0 = .inl p
  data : ∀ j, 0 < j → j < p → s.mem j = mem j
  suffix : OutputsSlice s.mem p (mem 0 :: (args ++ tail))

theorem resident (pos : 0 < p) :
    Resident zero mem p args tail (entry (less := less) r mem p args tail).data :=
  ⟨rfl,rfl,fun _ => data_at pos,suffix pos⟩

theorem load_resident {s : Data (model K less) r} (fit : p+1+is.length < 2^w)
    (len : args.length = is.length) (valid : Record.Valid w (mem 0 :: args))
    (nd : (zero::one::ptr::save::is).Nodup)
    (h : Resident zero mem p args tail s) :
    ∃ t, Exec w (load zero one ptr save is) s t
      (5+2*is.length) ∧ t.regs zero = .inl 0 ∧ t.regs one = .inl 1 ∧
      is.map t.regs = args ∧ (∀ j < p, t.mem j = mem j) ∧
      OutputsSlice t.mem (p+1+args.length) tail ∧ t.regs ptr = .inl (p+1+args.length) := by
  obtain ⟨hz,ho,hp,hs⟩ := (show zero ∉ one::ptr::save::is ∧ one ∉ ptr::save::is ∧
      ptr ∉ save::is ∧ (save::is).Nodup by simpa only [List.nodup_cons] using nd)
  simp only [List.mem_cons,not_or] at hz ho
  let d := (s.set one (.inl 1)).set ptr (.inl p)
  have first := exec_word (dst := one) (s := s) (by omega : 1 < 2^w)
  have second := exec_read (dst := ptr)
    (show (s.set one (.inl 1)).regs zero = .inl 0 by simp [Data.set,hz.1,h.zeroReg])
    (v := .inl p) h.pointer (Nat.two_pow_pos w) (by simp [admissible]; omega)
  have buf : OutputsSlice d.mem p ((mem 0 :: args) ++ tail) :=
    h.suffix
  obtain ⟨head,rest⟩ := Record.unpack buf
  obtain ⟨u,run,last,vals,keep,same⟩ := Record.read_spec (save::is)
    (show d.regs ptr = .inl p by simp [d,Data.set])
    (show d.regs one = .inl 1 by simp [d,Data.set,ho.1]) ho.1 hp
    (by simp [ho]) hs (by simp; omega) (by simp [len]) head valid
  rw [List.map_cons,List.cons.injEq] at vals
  have z : u.regs zero = .inl 0 := by
    rw [keep zero hz.2.1 (by simp [hz])]
    simp [d,Data.set,hz.1,hz.2.1,h.zeroReg]
  have o : u.regs one = .inl 1 := by
    rw [keep one ho.1 (by simp [ho])]
    simp [d,Data.set,ho.1]
  have write := Exec.store (M := model K less) (k := w) (x := u) (addr := zero) (src := save)
    (a := 0) (by simp [model,address,z]) (by rw [vals.1]; exact valid _ (.head _))
  rw [show 5+2*is.length = 1+(1+(2*(save::is).length+1)) by simp; omega]
  refine ⟨_,first.seq (second.seq (run.seq write)),z,o,vals.2,?_,?_,?_⟩
  · intro j hj
    by_cases eq : j = 0
    · subst j; simp [Data.write,vals.1]
    simp only [Data.write,Function.update_of_ne eq,same]
    exact h.data _ (Nat.pos_of_ne_zero eq) hj
  · intro i hi
    simp only [Data.write,Function.update_of_ne (by omega : p+1+args.length+i ≠ 0),same]
    rw [List.length_cons,show p+(args.length+1) = p+1+args.length by omega] at rest
    exact rest i hi
  rw [List.length_cons,← len,show p+(args.length+1) = p+1+args.length by omega] at last
  exact last

theorem load_cursor (pos : 0 < p) (fit : p+1+is.length < 2^w)
    (len : args.length = is.length) (valid : Record.Valid w (mem 0 :: args))
    (nd : (zero::one::ptr::save::is).Nodup) (tail : List (ℕ ⊕ K)) :
    ∃ t, Exec w (load zero one ptr save is) (entry (less := less) r mem p args tail).data t
      (5+2*is.length) ∧ t.regs zero = .inl 0 ∧ t.regs one = .inl 1 ∧
      is.map t.regs = args ∧ (∀ j < p, t.mem j = mem j) ∧
      OutputsSlice t.mem (p+1+args.length) tail ∧ t.regs ptr = .inl (p+1+args.length) := by
  exact load_resident fit len valid nd (resident pos)

theorem load_spec (pos : 0 < p) (fit : p+1+is.length < 2^w)
    (len : args.length = is.length) (valid : Record.Valid w (mem 0 :: args))
    (nd : (zero::one::ptr::save::is).Nodup) (tail : List (ℕ ⊕ K)) :
    ∃ t, Exec w (load zero one ptr save is) (entry (less := less) r mem p args tail).data t
      (5+2*is.length) ∧ t.regs zero = .inl 0 ∧ t.regs one = .inl 1 ∧
      is.map t.regs = args ∧ (∀ j < p, t.mem j = mem j) ∧
      OutputsSlice t.mem (p+1+args.length) tail := by
  obtain ⟨t,e,z,o,reg,same,out,_⟩ := load_cursor (r := r) (less := less) pos fit len valid nd tail
  exact ⟨t,e,z,o,reg,same,out⟩

end RAMLib.Algebraic.Header

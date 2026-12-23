module
public import Computation.Record.Writer
public import Computation.Algebraic.Allocation
public import Computation.Algebraic.CopySlice

/-! Append a constant array or a resident encoded slice to a record.
Both commands advance the same cursor used by scalar fields. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi n p : ℕ} {ptr len limit one value src : Fin r} {v : ℕ ⊕ K}
    {I : Data (model K less) r → Prop} {xs : List (ℕ ⊕ K)}

theorem Writer.fill (wide : hi < 2^w) (distinct : ptr ≠ limit)
    (ho : one ∉ ({ptr,limit} : Set (Fin r))) (hv : value ∉ ({ptr,limit} : Set (Fin r)))
    (read : ∀ s, I s → s.regs len = .inl n ∧ s.regs one = .inl 1 ∧ s.regs value = v)
    (valid : admissible w v = true)
    (stable : ∀ s t, I s → (∀ i, i ≠ ptr → i ≠ limit → t.regs i = s.regs i) →
      (∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) → I t) :
    Writer w ptr lo hi I (alloc ptr len limit one value) (List.replicate n v) (4*n+3) := by
  intro q s low room start pos
  rw [List.length_replicate] at room ⊢
  obtain ⟨l,inc,val⟩ := read s start
  obtain ⟨t,run,_,out,_,data,fr⟩ := alloc_spec pos l inc val (by omega : q+n < 2^w)
    valid distinct ho hv
  have keep (j) (hj : j < q ∨ q+n ≤ j) := fr.mem j (by simp; omega)
  refine ⟨t,run.within,stable s t start (fun i a b => fr.reg i (by simp [a,b]))
    (fun j hj => keep j (by omega)),out,?_,keep⟩
  intro i hi
  simpa using data i (by simpa using hi)

def appendArray (u : Tabulate r) (src : Fin r) : Code (model K less) r :=
  .seq (u.copy src) (.op (.alu .wordAdd u.dst ![u.dst,u.len]))

theorem Writer.copy (u : Tabulate r) (P : Fin r → Prop)
    (spare : ∀ j, P j → j ≠ u.idx ∧ j ≠ u.tmp ∧ j ≠ u.val)
    (fixed : P u.one ∧ P u.len ∧ P u.dst) (live : P src) (ne : u.idx ≠ u.val)
    (wide : hi < 2^w) (safe : p+xs.length ≤ lo ∨ hi ≤ p) (room : p+xs.length ≤ 2^w)
    (read : ∀ s, I s → s.regs u.one = .inl 1 ∧ s.regs u.len = .inl xs.length ∧
      s.regs src = .inl p ∧ OutputsSlice s.mem p xs)
    (valid : Valid w xs)
    (stable : ∀ s t, I s → (∀ i, P i → i ≠ u.dst → t.regs i = s.regs i) →
      (∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) → I t) :
    Writer w u.dst lo hi I (appendArray u src) xs (7*xs.length+4) := by
  intro q s low space start pos
  obtain ⟨one,num,base,cells⟩ := read s start
  obtain ⟨t,run,_,out,regs,rest⟩ := u.copySlice P spare fixed live ne one num pos base
    (by omega : xs.length < 2^w) (by omega) room (by omega) rfl cells valid
  have inc := exec_wordAdd (dst := u.dst) ((regs _ fixed.2.2).trans pos)
    ((regs _ fixed.2.1).trans num) (by omega : q+xs.length < 2^w)
  refine ⟨_,(run.seq inc).within.mono (by omega),stable s _ start ?_
    (fun j hj => rest j (by omega)),by simp [Data.set],out,rest⟩
  exact fun i hi ne => (Function.update_of_ne ne _ _).trans (regs i hi)

/-- Append an array computed from a resident source. The source invariant
can refer to register arguments and all memory outside the writer's span. -/
def appendComputed (u : Tabulate r) (element : Code (model K less) r) : Code (model K less) r :=
  .seq (u.program element) (.op (.alu .wordAdd u.dst ![u.dst,u.len]))

theorem Writer.tabulate (u : Tabulate r) (P : Fin r → Prop)
    {z : Fin n → ℕ ⊕ K} {element : Code (model K less) r} {b : ℕ}
    (spare : ∀ j, P j → j ≠ u.idx ∧ j ≠ u.tmp)
    (fixed : P u.one ∧ P u.len ∧ P u.dst) (wide : hi < 2^w)
    (read : ∀ s, I s → s.regs u.one = .inl 1 ∧ s.regs u.len = .inl n)
    (valid : ∀ j, admissible w (z j) = true)
    (stable : ∀ s t, I s → (∀ i, P i → i ≠ u.dst → t.regs i = s.regs i) →
      (∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) → I t)
    (pure : readOnly element)
    (eval : ∀ (j : Fin n) d, I d → d.regs u.idx = .inl j.val →
      ∃ e, Exec w element d e b ∧ e.regs u.val = z j ∧ e.regs u.idx = .inl j.val ∧
        (∀ i, P i → e.regs i = d.regs i) ∧ e.mem = d.mem) :
    Writer w u.dst lo hi I (Record.appendComputed u element) (List.ofFn z) (n*(b+5)+4) := by
  intro q s low space start pos
  rw [List.length_ofFn] at space ⊢
  obtain ⟨one,num⟩ := read s start
  obtain ⟨t,run,_,out,regs,rest⟩ := u.spec P spare fixed valid one num pos
    (by omega) (by omega) pure (fun j d h => eval j d
      (stable _ _ start (fun i hi _ => h.keep i hi) (fun k hk => h.rest k (by omega))) h.idx)
  have inc := exec_wordAdd (dst := u.dst) ((regs _ fixed.2.2).trans pos)
    ((regs _ fixed.2.1).trans num) (by omega : q+n < 2^w)
  refine ⟨_,(run.seq inc).within.mono (by rw [Nat.add_assoc b 3 2]; omega),stable s _ start ?_
    (fun j hj => rest j (by omega)),by simp [Data.set],?_,rest⟩
  · exact fun i hi ne => (Function.update_of_ne ne _ _).trans (regs i hi)
  intro i hi
  rw [List.getElem_ofFn]
  exact out ⟨i,by simpa using hi⟩

end RAMLib.Algebraic.Record

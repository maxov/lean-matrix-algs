module
public import Algorithms.Machine.Record.Pattern

/-! Attach a repeated register pattern to a sequence of writers.
The endpoint is computed from the incoming cursor and record count. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p n : ℕ} {s : Data (model K less) r} {ptr one stop : Fin r}
    {vs : List (ℕ ⊕ K)} {is : List (Fin r)}

variable {lo hi : ℕ} {I : Data (model K less) r → Prop}

def pattern (ptr one stop : Fin r) (is : List (Fin r)) (n : ℕ) : Code (model K less) r :=
  .seq (.op (.const stop (.word (n*is.length)))) <|
  .seq (.op (.alu .wordAdd stop ![ptr,stop])) <|
  .loop (belowLength ptr stop) (emit ptr one is)

theorem Writer.pattern (n : ℕ) (wide : hi < 2^w)
    (sep : one ≠ ptr) (ne : stop ≠ ptr) (inc : one ≠ stop)
    (free : ptr ∉ is) (spare : stop ∉ is) (pos : 0 < is.length)
    (read : ∀ s, I s → s.regs one = .inl 1 ∧ is.map s.regs = vs)
    (valid : Valid w vs)
    (stable : ∀ s t, I s → (∀ i, i ≠ ptr → i ≠ stop → t.regs i = s.regs i) →
      (∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) → I t) :
    Writer w ptr lo hi I (Record.pattern ptr one stop is n) (copies n vs)
      (n*(2*is.length+2)+4) := by
  intro p s low room start base
  obtain ⟨one',regs⟩ := read s start
  have size : vs.length = is.length := by rw [← regs,List.length_map]
  rw [copies_length,size] at room ⊢
  have fit := room.trans_lt wide
  let d := s.set stop (.inl (n*is.length))
  let u := d.set stop (.inl (p+n*is.length))
  have fixed (i) (hn : i ≠ stop) : u.regs i = s.regs i := by simp [u,d,Data.set,hn]
  have init := exec_word (s := s) (dst := stop) (by omega : n*is.length < 2^w)
  have add := exec_wordAdd (x := d) (a := ptr) (b := stop) (dst := stop)
    (by simp [d,Data.set,ne.symm,base]) (by simp [d,Data.set]) fit
  obtain ⟨t,go,last,data,keep,same⟩ := repeat_spec (s := u)
    ((fixed ptr ne.symm).trans base) ((fixed one inc).trans one')
    (stop := stop) (by simp [u,Data.set]) sep ne free pos fit
    ((List.map_congr_left (fun i hi => fixed i (by rintro rfl; contradiction))).trans regs) valid
  exact ⟨t,(init.within.seq (add.within.seq go)).mono (by omega),
    stable s t start (fun i hp hs => (keep i hp).trans (fixed i hs))
      (fun j hj => same j (by omega)),last,data,same⟩

end RAMLib.Algebraic.Record

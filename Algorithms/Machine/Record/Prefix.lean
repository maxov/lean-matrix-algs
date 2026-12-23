module
public import Algorithms.Machine.Record.Arrays
public import Algorithms.Machine.Algebraic.Literal

/-! Build a record above its source arrays. Seven registers suffice
for arbitrary sequences of literal fields and resident slices. -/
@[expose] public section
namespace RAMLib.Algebraic.Record.Prefix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {w p lo hi n b : ℕ} {s : Data (model K less) 7}
    {xs : List (ℕ ⊕ K)} {f : Code (model K less) 7}

structure Source (s : Data (model K less) 7) (lo : ℕ) (d : Data (model K less) 7) : Prop where
  one : d.regs 1 = .inl 1
  low : ∀ j, j < lo → d.mem j = s.mem j

abbrev Writes (s : Data (model K less) 7) (w lo hi : ℕ) :=
  Writer w 4 lo hi (Source s lo)

def word (n : ℕ) : Code (model K less) 7 :=
  .seq (.op (.const 6 (.word n))) (emit 4 1 [6])

def rational (q : ℚ) : Code (model K less) 7 :=
  .seq (.op (.const 6 (.rational q))) (emit 4 1 [6])

private theorem literal {v : ℕ ⊕ K} (wide : hi < 2^w) (valid : admissible w v = true)
    (set : ∀ d, Exec w f d (d.set 6 v) 1) :
    Writes s w lo hi (.seq f (emit 4 1 [6])) [v] 3 := by
  intro q d h room input cur
  obtain ⟨t,run,out,data,keep,rest⟩ := emit_spec (s := d.set 6 v) (ptr := 4) (one := 1)
    (vs := [v]) [6] cur input.one (by decide) (by decide) (room.trans_lt wide) rfl
    (by simpa [Valid])
  exact ⟨_,((set d).seq run).within,⟨(keep 1 (by decide)).trans input.one,
    fun j hj => (rest j (by omega)).trans (input.low j hj)⟩,out,data.slice,rest⟩

theorem word_spec (wide : hi < 2^w) (fit : n < 2^w) :
    Writes s w lo hi (word n) [.inl n] 3 :=
  literal wide (decide_eq_true fit) (fun _ => exec_word fit)

theorem rational_spec [CharZero K] (wide : hi < 2^w) (q : ℚ) :
    Writes s w lo hi (rational q) [.inr (q : K)] 3 :=
  literal wide rfl (fun _ => exec_rational w q)

def slots : Tabulate 7 := ⟨3,2,1,4,5,6,by decide,by decide⟩

def copy (p n : ℕ) : Code (model K less) 7 :=
  .seq (.op (.const 0 (.word p))) <| .seq (.op (.const 2 (.word n))) (appendArray slots 0)

theorem copy_spec (wide : hi < 2^w) (space : lo ≤ hi) (safe : p+n ≤ lo)
    (size : xs.length = n) (data : OutputsSlice s.mem p xs) (valid : Valid w xs) :
    Writes s w lo hi (copy p n) xs (7*n+6) := by
  subst n
  intro q d h room input cur
  let a := (d.set 0 (.inl p)).set 2 (.inl xs.length)
  have small : xs.length < 2^w := by omega
  have read : OutputsSlice a.mem p xs := keepSlice data (fun j _ hj => input.low j (by omega))
  obtain ⟨t,run,_,out,regs,rest⟩ := slots.copySlice (s := a) (src := 0)
    (fun i => i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4) (by decide) (by decide) (by decide) (by decide)
    input.one (n := xs.length) rfl cur (q := p) rfl small (by omega) (by omega)
    (.inl (by omega)) rfl read valid
  have next := exec_wordAdd (dst := 4) ((regs 4 (by decide)).trans cur)
    (v := xs.length) (regs 2 (by decide)) (by omega : q+xs.length < 2^w)
  have first := exec_word (s := d) (dst := 0) (by omega : p < 2^w)
  have second := exec_word (s := d.set 0 (.inl p)) (dst := 2) small
  refine ⟨_,(first.seq (second.seq (run.seq next))).within.mono (by omega),
    ⟨?_,fun j hj => (rest j (by omega)).trans (input.low j hj)⟩,rfl,out,rest⟩
  exact (regs 1 (by decide)).trans input.one

def build (lo : ℕ) (f : Code (model K less) 7) : Code (model K less) 7 :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 4 (.word lo))) f

theorem build_spec (h : Writes s w lo hi f xs b) (one : 1 < 2^w)
    (room : lo+xs.length ≤ hi) (wide : hi < 2^w) :
    ∃ t, ExecWithin w (build lo f) s t (b+2) ∧ OutputsSlice t.mem lo xs ∧
      ∀ j, j < lo ∨ lo+xs.length ≤ j → t.mem j = s.mem j := by
  obtain ⟨t,run,_,_,out,keep⟩ := h lo ((s.set 1 (.inl 1)).set 4 (.inl lo)) le_rfl room
    ⟨rfl,fun _ _ => rfl⟩ rfl
  exact ⟨_,((exec_word one).within.seq ((exec_word (by omega : lo < 2^w)).within.seq run)).mono
    (by omega),out,keep⟩

end RAMLib.Algebraic.Record.Prefix

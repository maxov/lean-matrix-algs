module
public import Algorithms.Machine.Algebraic.Journal.Frame
public import Algorithms.Machine.Record.Basic

/-! Read and log a relative address before a store. The compiler
writes the address and its old value in two adjacent cells. -/
@[expose] public section
namespace RAMLib.Algebraic.Journal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} {w lo hi base n : ℕ} {initial mem other : ℕ → ℕ ⊕ K}
variable [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {s t : Data (model K less) 10}
variable {r v p k cap fuel : ℕ} {x y : Data (model K less) r}
local notation "start" => p+r
local notation "stop" => p+r+2^w
variable {i : ℕ}

def append : Code M 10 := .seq (loadAt 5 2 1 3) (Record.emit 6 7 [2,5])

theorem append_spec (ptr : s.regs 6 = .inl base) (one : s.regs 7 = .inl 1)
    (addr : s.regs 1 = .inl lo) (idx : s.regs 3 = .inl i)
    (valid : admissible v (s.mem (lo+i)) = true)
    (fit : lo+i < 2^v) (room : base+2 < 2^v) :
    ∃ t, Exec v append s t 6 ∧ t.regs 6 = .inl (base+2) ∧
      (∀ j, j ∉ ([2,5,6] : List (Fin 10)) → t.regs j = s.regs j) ∧
      t.mem base = .inl (lo+i) ∧ t.mem (base+1) = s.mem (lo+i) ∧
      ∀ j, j < base ∨ base+2 ≤ j → t.mem j = s.mem j := by
  have load := exec_loadAt (dst := 5) (tmp := 2) addr idx fit valid
  let u := (s.set 2 (.inl (lo+i))).set 5 (s.mem (lo+i))
  obtain ⟨t,go,last,vals,reg,fr⟩ := Record.emit_spec (s := u) (ptr := 6) (one := 7)
    (vs := [.inl (lo+i),s.mem (lo+i)]) [2,5] (p := base) ptr one (by decide)
    (by decide) room rfl (by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl
      · exact decide_eq_true fit
      exact valid)
  refine ⟨t,load.seq go,last,?_,vals.1,vals.2.1,fr⟩
  intro j hj
  simp at hj
  rw [reg j hj.2.2]
  simp [u,Data.set,hj]

theorem Holds.fetch (h : Holds w v p k cap initial fuel x s) {a : Fin r}
    (eq : x.regs a = .inl i) (fit : i < 2^w) :
    ∃ t, Exec v (Registers.rename low (Spill.fetch 3 a)) s t 3 ∧
      Holds w v p k cap initial fuel x t ∧ t.regs 3 = .inl i := by
  obtain ⟨d,read,next,addr,_⟩ := h.1.fetch_slot (i := a) 3 (by decide)
    (by rw [eq]; exact decide_eq_true fit)
  obtain ⟨t,run,out,reg⟩ := Registers.invoke (by decide : 6 ≤ 10) read
  rw [← out] at next addr
  exact ⟨t,run,h.advance next reg (fun _ _ => rfl),addr.trans eq⟩

end RAMLib.Algebraic.Journal

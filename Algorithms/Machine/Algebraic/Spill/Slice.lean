module
public import Algorithms.Machine.Algebraic.Spill.Invoke

/-! Run a block with a private memory region and translate its returned
slice to an absolute address. Only the six local registers are needed. -/
@[expose] public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {α : Type*} {r w v p n : ℕ} {s : Data (model K less) 6}
    {y : Data (model K less) r} {ret : Fin r} {enc : ValueEncoding (model K less) α} {a : α}

def absolute (ret : Fin r) : Code M 6 :=
  .seq (fetch 3 ret) (.op (.alu .wordAdd 3 ![1,3]))

theorem Holds.absolute_spec {frame} (h : Holds w v p frame y s) (out : slice ret enc w a y) :
    ∃ t, Exec v (absolute ret) s t 4 ∧ slice 3 enc v a t ∧
      (∀ j, t.regs 3 = .inl j → p+r ≤ j ∧ j+(enc.encode a).length ≤ p+r+2^w) ∧
      ∀ j, j < p ∨ p+r+2^w ≤ j → t.mem j = frame j := by
  obtain ⟨q,ptr,fit,endAt,cells,valid⟩ := out
  have room := h.room
  have wide : w ≤ v := by
    by_contra! hlt
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega
  obtain ⟨d,read,hd,addr,_⟩ := h.fetch_slot (i := ret) 3 (by decide)
    (by rw [ptr]; exact decide_eq_true fit)
  have last := exec_wordAdd (dst := 3) hd.memory (addr.trans ptr) (by omega : p+r+q < 2^v)
  refine ⟨_,read.seq last,⟨_,rfl,by omega,by omega,?_,fun z hz => wider wide (valid z hz)⟩,?_,hd.keep⟩
  case refine_2 =>
    intro j hj
    have eq : p+r+q = j := Sum.inl.inj hj
    exact ⟨by omega,by omega⟩
  intro i hi
  change d.mem (p+r+q+i) = _
  rw [Nat.add_assoc (p+r),hd.data (q+i) ((Nat.add_lt_add_left hi q).trans_le endAt)]
  exact cells i hi

/-- Run a private block whose outputs stay at known offsets. -/
def runAt (p : ℕ) (c : Code M r) : Code M 6 :=
  .seq (.seq (.op (.const 0 (.word p))) (.op (.const 1 (.word (p+r)))))
    (compiler.compile c)

theorem runAt_spec {c : Code M r} (room : p+r+2^w ≤ 2^v)
    (e : ExecWithin w c (state r p s.mem) y n) :
    ∃ t, ExecWithin v (runAt p c) s t (10*n+2) ∧ Holds w v p s.mem y t := by
  have pos := Nat.two_pow_pos w
  let d := (s.set 0 (.inl p)).set 1 (.inl (p+r))
  have start : Exec v (show Code M 6 from .seq (.op (.const 0 (.word p)))
      (.op (.const 1 (.word (p+r))))) s d 2 :=
    (exec_word (by omega : p < 2^v)).seq (exec_word (by omega : p+r < 2^v))
  have h : Holds w v p s.mem (state r p s.mem) d :=
    ⟨room,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨u,go,post⟩ := run h e
  exact ⟨u,(start.within.seq go).mono (by omega),post⟩

def runSlice (p : ℕ) (c : Code M r) (ret : Fin r) : Code M 6 :=
  .seq (runAt p c) (absolute ret)

theorem runSlice_spec {c : Code M r} (room : p+r+2^w ≤ 2^v)
    (e : ExecWithin w c (state r p s.mem) y n) (out : slice ret enc w a y) :
    ∃ t, ExecWithin v (runSlice p c ret) s t (10*n+6) ∧ slice 3 enc v a t ∧
      (∀ j, t.regs 3 = .inl j → p+r ≤ j ∧ j+(enc.encode a).length ≤ p+r+2^w) ∧
      ∀ j, j < p ∨ p+r+2^w ≤ j → t.mem j = s.mem j := by
  obtain ⟨u,go,post⟩ := runAt_spec room e
  obtain ⟨t,finish,val,region,keep⟩ := post.absolute_spec out
  exact ⟨_,(go.seq finish.within).mono (by omega),val,region,keep⟩

end RAMLib.Algebraic.Spill

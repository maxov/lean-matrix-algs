import Algorithms.Matrix.Operator.Call
import Algorithms.Machine.Memory.Scratch

/-!
# Nested operator calls

The parent can spill the five word arguments of a query above all vector
buffers. The stack grows by five cells per nesting level, independent of
the number of calls. A child may use every cell of its own frame.
-/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

/-- Only vector space [u,v) and stack space [r,b) may change. -/
def Stable (s t : D) (u v r b : ℕ) :=
  ∀ j, j < u ∨ (v ≤ j ∧ j < r) ∨ b ≤ j → t.mem j = s.mem j

/-- A call can change the dimensions and all three bases. -/
def SharedRegs (s t : D) :=
  ∀ i : Reg, (i = 0 ∨ i = 1 ∨ 15 ≤ i.val) → t.regs i = s.regs i

namespace Stack
variable {w m n p q u v r b i j : ℕ} {s t d : D} {a : Cells} {src : Reg}

def push (src : Reg) : Block :=
  .seq (.op (.store 23 src)) (.op (.alu .wordAdd 23 ![23,1]))

def pop (dst : Reg) : Block :=
  .seq (.op (.alu .wordSub 23 ![23,1])) (.op (.load dst 23))

def put (s : D) (r j : ℕ) := (s.write r (.inl j)).set 23 (.inl (r+1))
def get (s : D) (r j : ℕ) (dst : Reg) := (s.set 23 (.inl r)).set dst (.inl j)

theorem push_spec (one : s.regs 1 = .inl 1) (sp : s.regs 23 = .inl r)
    (val : s.regs src = .inl j) (fit : r+1 < 2^w) (ok : j < 2^w) :
    Exec w (push src) s (put s r j) 2 := by
  have wr := Exec.store (x := s) (k := w) (addr := 23) (src := src) (a := r)
    (by simp [address,sp,show r < 2^w by omega]) (by rw [val]; exact decide_eq_true ok)
  rw [val] at wr
  exact wr.seq (exec_wordAdd (x := s.write r (.inl j)) (a := 23) (b := 1)
    (u := r) (v := 1) sp one fit)

theorem pop_spec (one : s.regs 1 = .inl 1) (sp : s.regs 23 = .inl (r+1))
    (val : s.mem r = .inl j) (fit : r+1 < 2^w) (ok : j < 2^w) :
    Exec w (pop src) s (get s r j src) 2 :=
  (exec_wordSub (dst := 23) sp one fit (by omega)).seq
    (exec_read (a := r) (addr := 23) (v := .inl j) rfl val (by omega) (decide_eq_true ok))

def save : Block :=
  .seq (push 14) <| .seq (push 2) <| .seq (push 7) <| .seq (push 5) (push 4)

def restore : Block :=
  .seq (pop 4) <| .seq (pop 5) <| .seq (pop 7) <| .seq (pop 2) (pop 14)

def protect (body : Block) : Block := .seq save (.seq body restore)

structure Saved (s : D) (r m n p q u : ℕ) : Prop where
  rows : s.mem r = .inl m
  cols : s.mem (r+1) = .inl n
  matrix : s.mem (r+2) = .inl p
  source : s.mem (r+3) = .inl q
  dest : s.mem (r+4) = .inl u

theorem save_spec (h : Args s m n p q u) (sp : s.regs 23 = .inl r)
    (space : Space w m n p q u a) (fit : r+5 < 2^w) :
    ∃ d, Exec w save s d 10 ∧ Args d m n p q u ∧ d.regs 23 = .inl (r+5) ∧
      Saved d r m n p q u ∧ Frame (M := real) {23} (Set.Ico r (r+5)) s d := by
  obtain ⟨mat,vec,room⟩ := space
  let d := put (put (put (put (put s r m) (r+1) n) (r+2) p) (r+3) q) (r+4) u
  have run : Exec w save s d 10 := by
    unfold save
    exact thenDo 8 (push_spec h.one sp h.rows (by omega) (by omega)) <|
      thenDo 6 (push_spec (r := r+1) (j := n) h.one rfl h.len (by omega) (by omega)) <|
      thenDo 4 (push_spec (r := r+2) (j := p) h.one rfl h.matrix (by omega) (by omega)) <|
      thenDo 2 (push_spec (r := r+3) (j := q) h.one rfl h.source (by omega) (by omega))
        (push_spec (r := r+4) (j := u) h.one rfl h.dest fit (by omega))
  refine ⟨d,run,⟨⟨h.one,h.len⟩,h.zero,h.rows,h.matrix,h.source,h.dest⟩,rfl,?_,?_,?_⟩
  · constructor <;> simp [d,put,Data.set,Data.write]
  · intro j hj
    simp [d,put,Data.set,Data.write,show j ≠ 23 from hj]
  · intro (j : ℕ) hj
    simp at hj
    simp [d,put,Data.set,Data.write,show j ≠ r by omega,show j ≠ r+1 by omega,
      show j ≠ r+2 by omega,show j ≠ r+3 by omega,show j ≠ r+4 by omega]

theorem restore_spec (saved : Saved d r m n p q u) (h : Args s m n p q u)
    (before : Frame (M := real) {23} (Set.Ico r (r+5)) s d) (sp : d.regs 23 = .inl (r+5))
    (space : Space w m n p q u a) (fit : r+5 < 2^w) (same : SharedRegs d t)
    (mem : ∀ j, r ≤ j → j < r+5 → t.mem j = d.mem j) (ptr : s.regs 23 = .inl r) :
    ∃ e, Exec w restore t e 10 ∧ Args e m n p q u ∧ Preserves s e ∧ e.mem = t.mem := by
  obtain ⟨mat,vec,room⟩ := space
  have one := (same 1 (by decide)).trans ((before.reg 1 (by decide)).trans h.one)
  have zero := (same 0 (by decide)).trans ((before.reg 0 (by decide)).trans h.zero)
  let e := get (get (get (get (get t (r+4) u 4) (r+3) q 5) (r+2) p 7) (r+1) n 2) r m 14
  have run : Exec w restore t e 10 := by
    unfold restore
    exact thenDo 8 (pop_spec one ((same 23 (by decide)).trans sp)
      ((mem _ (by omega) (by omega)).trans saved.dest) fit (by omega)) <|
      thenDo 6 (pop_spec (r := r+3) (j := q) one rfl
        ((mem _ (by omega) (by omega)).trans saved.source) (by omega) (by omega)) <|
      thenDo 4 (pop_spec (r := r+2) (j := p) one rfl
        ((mem _ (by omega) (by omega)).trans saved.matrix) (by omega) (by omega)) <|
      thenDo 2 (pop_spec (r := r+1) (j := n) one rfl
        ((mem _ (by omega) (by omega)).trans saved.cols) (by omega) (by omega))
        (pop_spec (r := r) (j := m) one rfl
          ((mem _ (by omega) (by omega)).trans saved.rows) (by omega) (by omega))
  refine ⟨e,run,⟨⟨one,rfl⟩,zero,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  intro l hl
  by_cases last : l = 23
  · subst l; exact ptr.symm
  by_cases rows : l = 14
  · subst l; exact h.rows.symm
  have live : l = 0 ∨ l = 1 ∨ 15 ≤ l.val := by unfold Live at hl; tauto
  have keep : e.regs l = t.regs l := by
    have ne : l ≠ 2 ∧ l ≠ 4 ∧ l ≠ 5 ∧ l ≠ 7 := by
      exact (by decide : ∀ i : Reg, Live i → i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 7) l hl
    simp [e,get,Data.set,last,rows,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2]
  exact keep.trans ((same _ live).trans (before.reg _ last))

/-- Hide a child call's argument registers. The parent sees the result vector
and recovers its original arguments for the next call. The child may write
anywhere in the remaining stack and in its own vector area. -/
theorem protect_spec {k l cost : ℕ} {body : Block} {y : Vec k}
    (h : Args s m n p q u) (sp : s.regs 23 = .inl r) (space : Space w m n p q u a)
    (last : l ≤ v) (sep : v ≤ r) (depth : r+5 ≤ b) (fit : b < 2^w)
    (child : ∀ d : D, Args d m n p q u → d.regs 23 = .inl (r+5) →
      (∀ j : ℕ, j < r → d.mem j = s.mem j) →
      ∃ t, ExecWithin w body d t cost ∧ Holds t l y ∧ SharedRegs d t ∧ Stable d t l v (r+5) b) :
    ∃ t, ExecWithin w (protect body) s t (cost+20) ∧ Holds t l y ∧
      Args t m n p q u ∧ Preserves s t ∧ Stable s t l v r b := by
  obtain ⟨d,start,args,ptr,saved,before⟩ := save_spec h sp space (depth.trans_lt fit)
  obtain ⟨t,run,out,keep,after⟩ := child d args ptr
    (fun j hj => before.mem j (by simp; omega))
  obtain ⟨e,finish,args',pres,mem⟩ := restore_spec saved h before ptr space
    (depth.trans_lt fit) keep (fun j lo hi => after j (by omega)) sp
  refine ⟨_,(start.within.seq (run.seq finish.within)).mono (by omega),
    fun i => (congrFun mem _).trans (out i),args',pres,?_⟩
  intro j hj
  exact (congrFun mem _).trans ((after _ (by omega)).trans (before.mem _ (by simp; omega)))

end Stack
end
end MatrixAlgorithms.Operator

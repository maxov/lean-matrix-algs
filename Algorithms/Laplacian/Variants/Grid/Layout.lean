import Algorithms.Laplacian.Variants.Grid.Column
import Algorithms.Laplacian.Variants.Tickets.Radix.Batch
import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Trial

/-! Compact streams occupy prefixes of the existing digit and fraction
columns. The unused last pivot slot becomes the draw cursor. The word
buffer overlaps the pool and row scratch before initialization. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {R M N d w n c : ℕ} {x : Arena N M} {s t : D} {z : ℕ → Fin R}

def first (x : Arena N M) := x.tickets - (N*M+N*M)
def second (x : Arena N M) := first x + N*M
def cursor (x : Arena (n+1) M) := x.tickets + n

def left (N : ℕ) (z : ℕ → Fin R) (i : ℕ) := z (N+2*i)
def right (N : ℕ) (z : ℕ → Fin R) (i : ℕ) := z (N+2*i+1)

structure Columns (x : Arena N M) (z : ℕ → Fin R) (d : ℕ) (s : D) : Prop where
  space : second x + N*M = x.tickets
  cap : d ≤ N*M
  a : ∀ j, j < d → s.mem (first x+j) = value true M (left N z j)
  b : ∀ j, j < d → s.mem (second x+j) = value true M (right N z j)
  u : ∀ j, j < d → s.mem (x.u+j) = value false M (left N z j)
  v : ∀ j, j < d → s.mem (x.v+j) = value false M (right N z j)

structure Source (x : Arena (n+1) M) (z : ℕ → Fin R) (d c : ℕ) (s : D) : Prop
    extends Columns x z d s where
  pick : ∀ j, j < n → s.mem (x.tickets+j) = .inr (Random.point (z j))
  pos : s.mem (cursor x) = .inl c

section
variable {x : Arena (n+1) M}

theorem Source.move (h : Source x z d c s) {b : ℕ}
    (pos : t.mem (cursor x) = .inl b)
    (mem : ∀ i, i < x.pool → i ≠ cursor x → t.mem i = s.mem i) :
    Source x z d b t := by
  have e := x.layout
  have a := h.space
  have cap := h.cap
  have col : first x + (n+1)*M = second x := rfl
  unfold cursor at mem
  exact ⟨⟨a,cap,fun j hj => (mem _ (by omega) (by omega)).trans (h.a j hj),
    fun j hj => (mem _ (by omega) (by omega)).trans (h.b j hj),
    fun j hj => (mem _ (by omega) (by omega)).trans (h.u j hj),
    fun j hj => (mem _ (by omega) (by omega)).trans (h.v j hj)⟩,
    fun j hj => (mem _ (by omega) (by omega)).trans (h.pick j hj),pos⟩

theorem Source.keep (h : Source x z d c s)
    (mem : ∀ i, i < x.pool → t.mem i = s.mem i) : Source x z d c t :=
  h.move ((mem _ (by have := x.layout; unfold cursor; omega)).trans h.pos)
    (fun i hi _ => mem i hi)
end

structure Plan (x : Arena N M) (d R : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  alphabet : s.regs 7 = .inl R
  a : s.regs 13 = .inl (first x)
  b : s.regs 14 = .inl (second x)
  u : s.regs 15 = .inl x.u
  v : s.regs 16 = .inl x.v
  pivots : s.regs 17 = .inl x.pool
  left : s.regs 18 = .inl (x.pool+N)
  scale : s.regs 19 = .inl M
  right : s.regs 20 = .inl (x.pool+N+1)
  stride : s.regs 21 = .inl 2
  len : s.regs 22 = .inl d
  size : s.regs 23 = .inl N

theorem Plan.keep (h : Plan x d R s) (fr : ∀ i, Fixed i → t.regs i = s.regs i) :
    Plan x d R t := by
  cases h
  constructor <;> rwa [fr _ (by decide)]

def pointers : Block :=
  .seq (.op (.alu .wordSub 17 ![4,23])) <|
  .seq (.op (.copy 18 4)) <|
  .seq (.op (.alu .wordAdd 20 ![4,1])) <|
  .seq (.op (.alu .wordAdd 21 ![1,1])) <|
  .seq (.op (.alu .wordMul 8 ![23,19])) <|
  .seq (.op (.alu .wordSub 16 ![17,8])) <|
  .seq (.op (.alu .wordSub 15 ![16,8])) <|
  .seq (.op (.alu .wordSub 12 ![15,23])) <|
  .seq (.op (.alu .wordSub 14 ![12,8])) <|
  .seq (.op (.alu .wordSub 13 ![14,8])) <|
  .seq (.op (.load 22 13)) <|
  .seq (.op (.alu .wordSub 7 ![13,1])) (.op (.load 7 7))

theorem pointers_spec (h : Header x s) (base : s.regs 4 = .inl x.flags)
    (space : second x + N*M = x.tickets) {p : ℕ} (off : p+1 = first x)
    (alpha : s.mem p = .inl R) (limit : s.mem (first x) = .inl d)
    (wide : R < 2^w) (cap : d ≤ N*M) (fit : x.high < 2^w) :
    ∃ t, Exec w pointers s t 13 ∧ Plan x d R t ∧ t.regs 12 = .inl x.tickets ∧ t.mem = s.mem := by
  have e := x.layout
  have c : first x+N*M = second x := rfl
  have fit' : x.flags+1 < 2^w := by omega
  have two : 1+1 < 2^w := by omega
  refine ⟨_,thenDo 12 (back (i := x.pool) (j := N) base h.dim (by omega)) <|
    thenDo 11 (exec_copy (n := x.flags) (by exact base) (by omega)) <|
    thenDo 10 (exec_wordAdd (u := x.flags) (v := 1) (by exact base) (by exact h.one) fit') <|
    thenDo 9 (exec_wordAdd (u := 1) (v := 1) (by exact h.one) (by exact h.one) two) <|
    thenDo 8 (exec_wordMul (i := N) (j := M) (by exact h.dim) (by exact h.size)
      (by omega) (by omega) (by omega)) <|
    thenDo 7 (back (i := x.v) (j := N*M) rfl rfl (by omega)) <|
    thenDo 6 (back (i := x.u) (j := N*M) rfl rfl (by omega)) <|
    thenDo 5 (back (i := x.tickets) (j := N) rfl (by exact h.dim) (by omega)) <|
    thenDo 4 (back (i := second x) (j := N*M) (by rw [space]; rfl) rfl (by omega)) <|
    thenDo 3 (back (i := first x) (j := N*M) rfl rfl (by omega)) <|
    thenDo 2 (exec_read (v := .inl d) (a := first x) rfl (by exact limit) (by omega) (decide_eq_true (by omega : d < 2^w))) <|
    thenDo 1 (back (i := p) (j := 1) (by rw [off]; rfl) (by exact h.one) (by omega))
      (exec_read (v := .inl R) (a := p) rfl (by exact alpha) (by omega) (decide_eq_true wide)),
      ⟨h.zero,h.one,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h.size,rfl,rfl,rfl,h.dim⟩,rfl,rfl⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

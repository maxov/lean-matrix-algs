module
public import Algorithms.Foundations.Sequence.Guide
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.Algebraic.Scan

/-! Parent-pointer traversal on Frontier. Each record consists of a
parent pointer and an offset. A zero pointer terminates the traversal.
Register 2 is the current address, 3 the accumulated position and 4
the last nonzero address. Registers 0 and 1 hold zero and one. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathLookup
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence

abbrev State := Data real 7

def advance : Code real 7 :=
  .seq (.op (.copy 4 2)) <|
  .seq (loadAt 5 6 2 1) <|
  .seq (.op (.alu .wordAdd 3 ![3,5])) <|
  .op (.load 2 2)

def walk : Code real 7 := .loop (belowLength 0 2) advance

structure At (s : State) (p i : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  ptr : s.regs 2 = .inl p
  rank : s.regs 3 = .inl i

variable {w p i j q : ℕ} {s : State}

theorem advance_spec (atP : At s p i) (room : p+1 < 2^w)
    (parent : s.mem p = .inl q) (offset : s.mem (p+1) = .inl j)
    (fits : q < 2^w) (sum : i+j < 2^w) :
    ∃ t, Exec w advance s t 5 ∧ At t q (i+j) ∧ t.regs 4 = .inl p ∧ t.mem = s.mem := by
  refine ⟨_,thenDo 4 (exec_copy atP.ptr (by omega)) <|
    thenDo 2 (exec_loadWordAt (a := p) (i := 1) (j := j) (by exact atP.ptr)
      (by exact atP.one) room (by omega) (by exact offset)) <|
    thenDo 1 (exec_wordAdd (u := i) (v := j) (by exact atP.rank) rfl sum) <|
    exec_read (a := p) (v := .inl q) (by exact atP.ptr) (by exact parent) (by omega)
      (decide_eq_true fits),⟨?_,?_,rfl,rfl⟩,rfl,rfl⟩
  · exact atP.zero
  · exact atP.one

variable {α : Type} {g : Guide α} {addr : ℕ → α → ℕ} {b : ℕ}

def next (addr : ℕ → α → ℕ) (n : ℕ) : Option (α × ℕ) → ℕ × ℕ
  | none => (0,0)
  | some (y,d) => (addr (n+1) y,d)

structure Stored (w b : ℕ) (addr : ℕ → α → ℕ) (g : Guide α) (s : State) : Prop where
  range : ∀ n < b, ∀ x, 0 < addr n x ∧ addr n x+1 < 2^w
  ptr : ∀ n < b, ∀ x, s.mem (addr n x) = .inl (next addr n (g n x)).1
  off : ∀ n < b, ∀ x, s.mem (addr n x + 1) = .inl (next addr n (g n x)).2

theorem Stored.frame {t : State} (table : Stored w b addr g s) (same : t.mem = s.mem) :
    Stored w b addr g t :=
  ⟨table.range,fun n h x => by rw [same]; exact table.ptr n h x,
    fun n h x => by rw [same]; exact table.off n h x⟩


theorem guard (hp : At s p i) (fit : p < 2^w) :
    (belowLength 0 2).eval w s = some (decide (0 < p)) :=
  wordLt_eval (by omega) fit hp.zero hp.ptr

theorem seek_height (g : Guide α) (fuel n : ℕ) (x : α) :
    n ≤ (g.seek fuel n x).height := by
  induction fuel generalizing n x with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [Guide.seek]
    split
    · exact le_rfl
    next y d _ => exact (Nat.le_succ n).trans (ih (n+1) y)

theorem walk_spec (table : Stored w b addr g s) (fuel n : ℕ) (x : α)
    (start : At s (addr n x) i) (depth : n+fuel = b)
    (stop : (g.seek fuel n x).height < b)
    (fit : i+(g.seek fuel n x).index < 2^w) :
    let c := g.seek fuel n x
    ∃ t, Exec w walk s t (7*(c.height-n+1)+2) ∧ At t 0 (i+c.index) ∧
      t.regs 4 = .inl (addr c.height c.key) ∧ t.mem = s.mem := by
  induction fuel generalizing n x s i with
  | zero =>
    change n < b at stop
    omega
  | succ fuel ih =>
    have small : n < b := by omega
    obtain ⟨pos,room⟩ := table.range n small x
    have link := table.ptr n small x
    have offset := table.off n small x
    have yes := (guard (w := w) start (by omega)).trans (by simp [pos] :
      some (decide (0 < addr n x)) = some true)
    rw [Guide.seek] at stop fit ⊢
    cases eq : g n x with
    | none =>
      rw [eq] at link offset fit
      obtain ⟨a,run,ha,old,same⟩ := advance_spec start room (q := 0) (j := 0)
        link offset (by omega) fit
      have no := (guard (w := w) ha (by omega)).trans (by simp : some (decide (0 < 0)) = some false)
      simp only [Nat.sub_self]
      exact ⟨a,.loop_iter (m := 5) (n := 2) yes run (.loop_exit no),ha,old,same⟩
    | some pair =>
      obtain ⟨y,d⟩ := pair
      rw [eq] at link offset fit stop
      simp only [Guide.Cursor.add] at fit stop ⊢
      have ge := seek_height g fuel (n+1) y
      have room' := (table.range (n+1) (by omega) y).2
      obtain ⟨a,run,ha,_,same⟩ := advance_spec start room (q := addr (n+1) y) (j := d)
        link offset (by omega) (by omega)
      obtain ⟨t,tail,ht,endAt,mem⟩ := ih (table.frame same) (n+1) y ha (by omega) stop (by omega)
      refine ⟨t,?_,by rwa [← Nat.add_assoc],endAt,mem.trans same⟩
      rw [show 7*((g.seek fuel (n+1) y).height-n+1)+2 =
        5 + (7*((g.seek fuel (n+1) y).height-(n+1)+1)+2) + 2 by omega]
      exact .loop_iter yes run tail

theorem locate {t : Tree α j} {x : α} (table : Stored w b addr g s)
    (indexed : Guide.Root g t) (fit : t.items.length < 2^b) (wide : b ≤ w)
    (loc : t.keys[i]? = some x) (start : At s (addr 0 x) 0) :
    ∃ u, Exec w walk s u (7*(j+1)+2) ∧ At u 0 i ∧
      u.regs 4 = .inl (addr j t.key) ∧ u.mem = s.mem := by
  have found := indexed.locate loc fit
  have bound : i < t.keys.length := List.getElem?_eq_some_iff.mp loc |>.choose
  have fi : i < 2^w := by
    rw [Tree.keys,List.length_map] at bound
    exact (bound.trans fit).trans_le (Nat.pow_le_pow_right (by decide) wide)
  have result := walk_spec table b 0 x start (by simp)
    (by rw [found]; exact Rope.height_lt _ fit) (by rw [found]; simpa)
  simpa only [found,Nat.sub_zero,Nat.zero_add] using result

end RAMLib.Algebraic.PathLookup

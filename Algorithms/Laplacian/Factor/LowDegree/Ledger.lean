import Algorithms.Laplacian.Elimination.Theory.Incidence.Degrees
import Algorithms.Laplacian.Factor.Common.Sample

/-! Live degrees are historical lengths minus one counter per row.
The array and the running sum use the end of the old ticket region. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {N M w n p q : ℕ} {x : Arena N M} {s t : D}

def base (x : Arena N M) := x.pool - 2 - N

theorem room (x : Arena N M) (big : N ≤ N*M) (hn : 2 ≤ N) :
    x.tickets ≤ base x ∧ base x + N + 2 = x.pool := by
  have := x.layout
  unfold base
  omega

structure Counters (x : Arena N M) (V : Finset (Fin N)) (a : Store N) (L : Bag N)
    (s : D) : Prop where
  closed : Low.Closed V a
  value : s.mem (base x+N) = .inl (Low.total a.edges)
  row : ∀ i ∈ V, ∃ b, s.mem (base x+i.val) = .inl b ∧ degree L i = degree a.edges i + b

def locate : Block :=
  .seq (.op (.alu .wordSub 14 ![20,23])) <|
  .seq (.op (.alu .wordSub 14 ![14,23])) <|
  .seq (.op (.alu .wordSub 14 ![14,1])) <|
  .seq (.op (.alu .wordSub 14 ![14,1])) (.op (.alu .wordSub 14 ![14,23]))

theorem locate_spec (h : Header x s) (off : base x + N + 2 = x.pool) (fit : x.high < 2^w) :
    ∃ y, Exec w locate s y 5 ∧ y.regs 14 = .inl (base x) := by
  have eq := x.layout
  refine ⟨_,thenDo 4 (back (i := x.flags) (j := N) h.lengths h.dim (by omega)) <|
    thenDo 3 (back (i := x.pool) (j := N) rfl (by exact h.dim) (by omega)) <|
    thenDo 2 (back (i := base x+N+1) (j := 1)
      (by rw [show base x+N+1+1 = x.pool by omega]; rfl) (by exact h.one) (by omega)) <|
    thenDo 1 (back (i := base x+N) (j := 1) rfl (by exact h.one) (by omega))
      (back (i := base x) (j := N) rfl (by exact h.dim) (by omega)),rfl⟩

abbrev Safe (i : Reg) := i ≠ 3 ∧ (i.val < 8 ∨ 15 ≤ i.val)

theorem saved {code : Block} (e : ExecWithin w code s t q)
    (check : ∀ i : Reg, Safe i → code.ops.all fun o => decide (Frame.destination o ≠ some i)) :
    ∀ i, Safe i → t.regs i = s.regs i := fun i h => Frame.saved e i (check i h)

def sweep (len : Reg) (start body : Block) : Block :=
  .seq locate <| .seq start <| .seq (.op (.const 3 (.word 0))) <|
  .seq (.loop (belowLength 3 len) body) (storeAt 12 11 14 23)

structure Cursor {N : ℕ} (p v i : ℕ) (s y : D) : Prop where
  ptr : y.regs 14 = .inl p
  acc : y.regs 12 = .inl v
  idx : y.regs 3 = .inl i
  keep : ∀ j, Safe j → y.regs j = s.regs j
  mem : Outside s y p N

theorem sweep_spec {len : Reg} {start body : Block} {b c d : ℕ}
    (h : Header x s) (off : base x + N + 2 = x.pool) (fit : x.high < 2^w)
    (safe : Safe len) (size : s.regs len = .inl d) (small : d < 2^w)
    (v : ℕ → ℕ) (P : ℕ → D → Prop) (last : v d < 2^w)
    (init : ∀ y, Exec w locate s y 5 → y.regs 14 = .inl (base x) →
      ∃ z, Exec w start y z c ∧ Cursor (N := N) (base x) (v 0) 0 s (z.set 3 (.inl 0)) ∧
        P 0 (z.set 3 (.inl 0)))
    (step : ∀ i y, Cursor (N := N) (base x) (v i) i s y → P i y → i < d →
      ∃ z, ExecWithin w body y z b ∧ Cursor (N := N) (base x) (v (i+1)) (i+1) s z ∧ P (i+1) z) :
    ∃ t, ExecWithin w (sweep len start body) s t (5+(c+(1+(d*(b+2)+2+2)))) ∧
      t.mem (base x+N) = .inl (v d) ∧ (∀ j, Safe j → t.regs j = s.regs j) ∧
      Outside s t (base x) (N+1) ∧
      ∃ y, P d y ∧ ∀ i : Fin N, t.mem (base x+i.val) = y.mem (base x+i.val) := by
  obtain ⟨a,loc,base'⟩ := locate_spec h off fit
  obtain ⟨z,prep,cur,ok⟩ := init a loc base'
  obtain ⟨u,loop,cursor,done⟩ := scan (body := body) (b := b) 3 len small
    (fun i y => Cursor (N := N) (base x) (v i) i s y ∧ P i y)
    (fun _ _ g => ⟨g.1.idx,(g.1.keep len safe).trans size⟩) ⟨cur,ok⟩
    (fun i y g hi => step i y g.1 g.2 hi)
  have eq := x.layout
  have put := exec_storeWordAt (src := 12) (tmp := 11) cursor.ptr
    ((cursor.keep 23 (by decide)).trans h.dim) (by omega : base x+N < 2^w) (by decide) cursor.acc last
  refine ⟨_,loc.within.seq (prep.within.seq ((exec_word (Nat.two_pow_pos w)).within.seq
    (loop.seq put.within))),Function.update_self ..,?_,?_,u,done,?_⟩
  · intro j hj
    exact (saved put.within (by decide) j hj).trans (cursor.keep j hj)
  · intro i hi
    exact (Function.update_of_ne (by omega : i ≠ base x+N) _ _).trans (cursor.mem i (by omega))
  intro i
  exact Function.update_of_ne (by omega : base x+i.val ≠ base x+N) _ _

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot

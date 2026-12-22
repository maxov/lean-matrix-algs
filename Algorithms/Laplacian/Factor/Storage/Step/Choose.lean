import Algorithms.Laplacian.Factor.Storage.Setup.Layout

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {N M w n q : ℕ} {s t : D} {x : Arena N M} {a : Store N} {k : Fin N}
  {V dead : Finset (Fin N)} {H : Bag N} {supply : Supply N M} {v : Fin q → Fin N}

theorem back {i j : ℕ} {a b r : Reg} (base : s.regs a = .inl (i+j))
    (delta : s.regs b = .inl j) (fit : i+j < 2^w) :
    Exec (M := real) w (.op (.alu .wordSub r ![a,b])) s (s.set r (.inl i)) 1 := by
  simpa only [Nat.add_sub_cancel] using exec_wordSub (dst := r) base delta fit (by omega)

def pick : Block :=
  .seq (.op (.alu .wordMul 11 ![23,19])) <|
  .seq (.op (.alu .wordSub 13 ![4,11])) <|
  .seq (.op (.alu .wordSub 13 ![13,11])) <|
  .seq (.op (.alu .wordSub 13 ![13,23])) <|
  .seq (.op (.alu .wordSub 8 ![2,1])) (loadAt 13 13 13 8)

theorem pick_cell {u : Ticket} {v : Fin (q+1) → Fin N}
    (h : Header x s) (pool : Pool.Machine.Stored V v x.pool s)
    (z : s.mem (x.tickets+q) = .inr u.val) (hq : q+1 ≤ N) (fit : x.high < 2^w) :
    ∃ t, Exec w pick s t 7 ∧ t.regs 13 = .inr u.val ∧
      Pool.Machine.Stored V v x.pool t := by
  have eq := x.layout
  refine ⟨_,thenDo 6 (exec_wordMul h.dim h.size (by omega) (by omega) (by omega)) <|
    thenDo 5 (back (i := x.v) (j := N*M) (by exact pool.base) rfl (by omega)) <|
    thenDo 4 (back (i := x.u) (j := N*M) rfl rfl (by omega)) <|
    thenDo 3 (back (i := x.tickets) (j := N) rfl (by exact h.dim) (by omega)) <|
    thenDo 2 (back (i := q) (j := 1) (by exact pool.size) (by exact h.one) (by omega))
      (exec_loadFieldAt (a := x.tickets) (i := q) rfl rfl (by omega) z),
    rfl,⟨pool.one,pool.size,pool.base,pool.labels,pool.inj,pool.mem⟩⟩

theorem pick_spec {v : Fin (q+1) → Fin N}
    (h : Header x s) (pool : Pool.Machine.Stored V v x.pool s)
    (z : Loaded x supply s) (hq : q+1 ≤ N) (fit : x.high < 2^w) :
    ∃ t, Exec w pick s t 7 ∧ t.regs 13 = .inr (supply.pick ⟨q,hq⟩).val ∧
      Pool.Machine.Stored V v x.pool t :=
  pick_cell h pool (u := supply.pick ⟨q,hq⟩) (z.pick ⟨q,hq⟩) hq fit

def select : Block := .seq pick Pool.Machine.program

def point : Block :=
  .seq (.op (.copy 14 2)) <| .seq (.op (.copy 18 8)) <|
  .seq (.op (.alu .wordAdd 17 ![4,23])) <|
  .seq (.op (.alu .wordSub 16 ![22,21])) <|
  .seq (.op (.alu .wordAdd 16 ![22,16])) (.op (.alu .wordAdd 15 ![16,19]))

theorem point_spec (h : Header x s) (base : s.regs 4 = .inl x.pool)
    (chosen : s.regs 8 = .inl k.val) (left : s.regs 2 = .inl q)
    (hq : q ≤ N) (fit : x.high < 2^w) :
    ∃ t, Exec w point s t 6 ∧ t.regs 14 = .inl q ∧
      Reader N (N*M) x.rows x.flags x.ends x.wt k t := by
  have eq := x.layout
  have off : x.ends = values x.rows N (N*M)+N*(N*M) := rfl
  refine ⟨_,thenDo 5 (exec_copy left (by omega)) <|
    thenDo 4 (exec_copy (n := k.val) (by exact chosen) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := x.pool) (v := N) (by exact base) (by exact h.dim) (by omega)) <|
    thenDo 2 (exec_wordSub (i := values x.rows N (N*M)) (j := ids x.rows N)
      (by exact h.weights) (by exact h.labels) (by omega) (by unfold values; omega)) <|
    thenDo 1 (exec_wordAdd (u := values x.rows N (N*M)) (v := N*(N*M))
      (by exact h.weights) (by change Sum.inl (ids x.rows N+N*(N*M)-ids x.rows N) = _; simp)
      (by omega))
      (exec_wordAdd (u := x.ends) (v := M) rfl (by exact h.size) (by omega)),
    rfl,⟨⟨h.one,h.lengths,h.labels,h.weights,h.dim⟩,h.zero,rfl,rfl,rfl,rfl⟩⟩

def choose : Block := .seq select point

theorem choose_cell {u : Ticket} {v : Fin (q+1) → Fin (n+1)} {x : Arena (n+1) M}
    {V : Finset (Fin (n+1))}
    (h : Header x s) (pool : Pool.Machine.Stored V v x.pool s)
    (z : s.mem (x.tickets+q) = .inr u.val) (hq : q+1 ≤ n+1) (fit : x.high < 2^w) :
    let i := Pool.slot (m := q) u.val u.property
    let k := v i
    ∃ t, ExecWithin w choose s t (7+Pool.Machine.fee (q+1)+6) ∧
      Pool.Machine.Stored (V.erase k) (v ∘ Pool.remove i) x.pool t ∧
      t.regs 14 = .inl q ∧ t.regs 19 = .inl M ∧
      Reader (n+1) ((n+1)*M) x.rows x.flags x.ends x.wt k t ∧ Outside s t x.pool (n+1) := by
  have eq := x.layout
  obtain ⟨u₀,init,ticket,p⟩ := pick_cell h pool z hq fit
  have fr := Frame.scratch init.within {i | 8 ≤ i.val ∧ i.val ≤ 13} (by decide)
  obtain ⟨d,run,out,rest,keep⟩ := Pool.Machine.measured p ticket u.property
    (by omega : 2*(q+1) < 2^w) (by omega) (by omega)
  have hd := h.keep (t := d) (by
    intro j hj
    have fact : ∀ j : Reg, HighReg j → j ∉ {i : Reg | i = 2 ∨ 8 ≤ i ∧ i ≤ 14} ∧
        j ∉ {i : Reg | 8 ≤ i.val ∧ i.val ≤ 13} := by decide
    exact (keep.reg _ (fact j hj).1).trans (fr.reg _ (fact j hj).2))
  let i := Pool.slot (m := q) u.val u.property
  obtain ⟨t,more,len,r⟩ := point_spec (k := v i) hd rest.base out rest.size (by omega) fit
  have f := Frame.scratch more.within {i | 14 ≤ i.val ∧ i.val ≤ 18} (by decide)
  refine ⟨_,(init.within.seq run).seq more.within,
    ⟨r.one,(f.reg 2 (by decide)).trans rest.size,(f.reg 4 (by decide)).trans rest.base,
      fun j => (congrFun f.mem_eq _).trans (rest.labels j),rest.inj,rest.mem⟩,
    len,(f.reg 19 (by decide)).trans hd.size,r,?_⟩
  intro j hj
  have ne : j ≠ x.pool+i.val := by omega
  rw [f.mem_eq,keep.mem _ ne,fr.mem_eq]

theorem choose_spec {v : Fin (q+1) → Fin (n+1)} {x : Arena (n+1) M}
    {V : Finset (Fin (n+1))} {supply : Supply (n+1) M}
    (h : Header x s) (pool : Pool.Machine.Stored V v x.pool s)
    (z : Loaded x supply s) (hq : q+1 ≤ n+1) (fit : x.high < 2^w) :
    let i := slot supply hq
    let k := v i
    ∃ t, ExecWithin w choose s t (7+Pool.Machine.fee (q+1)+6) ∧
      Pool.Machine.Stored (V.erase k) (v ∘ Pool.remove i) x.pool t ∧
      t.regs 14 = .inl q ∧ t.regs 19 = .inl M ∧
      Reader (n+1) ((n+1)*M) x.rows x.flags x.ends x.wt k t ∧ Outside s t x.pool (n+1) :=
  choose_cell h pool (u := supply.pick ⟨q,hq⟩) (z.pick ⟨q,hq⟩) hq fit

end
end GraphAlgorithms.Elim.Incidence.Machine

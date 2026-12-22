import GraphAlgorithms.Sampled.Online.Clique
import GraphAlgorithms.Sampled.Step.Choose

/-! The cell immediately before the pool holds the digit cardinality.
The unused address ranges of the older tape layout need no initialization. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {M n q pc H B u c : ℕ} {s : Source} {x : Arena (n+1) M} {y : D}
    {V : Finset (Fin (n+1))} {v : Fin (q+1) → Fin (n+1)}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def ReadyRadix (s : Source) (x : Arena (n+1) M) (y : D) :=
  y.mem (x.pool-1) = .inl (2^s.bits)

def read : Block := .seq (.op (.alu .wordSub 5 ![4,1])) (.op (.load 5 5))
def remove : Block := .seq Pool.Machine.pop point
def pivot : Flat.Block 24 := .seq (.cpu read) (.seq Uniform.sample (.cpu remove))

structure Pick (x : Arena (n+1) M) (V : Finset (Fin (n+1))) (v : Fin (q+1) → Fin (n+1))
    (y : D) (i : Fin (q+1)) (z : D) : Prop where
  pool : Pool.Machine.Stored (V.erase (v i)) (v ∘ Pool.remove i) x.pool z
  left : z.regs 14 = .inl q
  size : z.regs 19 = .inl M
  reader : Reader (n+1) ((n+1)*M) x.rows x.flags x.ends x.wt (v i) z
  mem : Outside y z x.pool (n+1)

theorem remove_spec (h : Header x y) (pool : Pool.Machine.Stored V v x.pool y)
    (i : Fin (q+1)) (idx : y.regs 8 = .inl i.val)
    (hq : q+1 ≤ n+1) {w : ℕ} (fit : x.high < 2^w) :
    ∃ z, Exec w remove y z 12 ∧ Pick x V v y i z := by
  have eq := x.layout
  obtain ⟨d,run,out,rest,keep⟩ := Pool.Machine.pop_spec (w := w) pool i idx (by omega) (by omega) (by omega)
  have hd := h.keep (t := d) (by
    intro j hj
    exact keep.reg j ((show ∀ j : Reg, HighReg j → j ∉ {i : Reg | i = 2 ∨ 8 ≤ i ∧ i ≤ 14}
      by decide) _ hj))
  obtain ⟨t,more,len,r⟩ := point_spec (k := v i) hd rest.base out rest.size (by omega) fit
  have f := Frame.scratch more.within {i | 14 ≤ i.val ∧ i.val ≤ 18} (by decide)
  refine ⟨_,run.seq more,⟨r.one,(f.reg 2 (by decide)).trans rest.size,
    (f.reg 4 (by decide)).trans rest.base,fun j => (congrFun f.mem_eq _).trans (rest.labels j),
    rest.inj,rest.mem⟩,len,(f.reg 19 (by decide)).trans hd.size,r,?_⟩
  intro j hj
  rw [f.mem_eq,keep.mem _ (show j ≠ x.pool+i.val by omega)]

theorem pivot_spec (h : Header x y) (pool : Pool.Machine.Stored V v x.pool y)
    (radix : ReadyRadix s x y) (hq : q+1 ≤ n+1) (fit : x.high < 2^s.width)
    (wide : 2*(q+1) ≤ 2^s.bits) (loss : (↑(q+1:ℕ):ℝ)/(↑(2^s.bits:ℕ):ℝ) ≤ δ)
    (place : Flat.Placed s program pc pivot)
    (f : Fin (q+1) → ℝ) (done : ∀ i z, Pick x V v y i z →
      Tally (Flat.step s program) score (pc+pivot.size,z) H B δ
        (u+(Tally.unitTime s+14)) (c+1) (f i)) :
    Tally (Flat.step s program) score (pc,y) H B δ u c (Random.mean f) := by
  have eq := x.layout
  let a := (y.set 5 (.inl (x.pool-1))).set 5 (.inl (2^s.bits))
  have run : Exec s.width read y a 2 :=
    thenDo 1 (exec_wordSub pool.base h.one (by omega) (by omega))
      (exec_read (a := x.pool-1) (v := .inl (2^s.bits)) rfl (by exact radix)
        (by omega) (decide_eq_true s.fits))
  apply Tally.cpu place.left run.within
  have src : Uniform.Input s (q+1) a := ⟨Nat.succ_pos _,wide,h.one,pool.size,rfl⟩
  apply Tally.uniform src place.right.left loss f
  intro i
  let z := Uniform.state a (q+1) (2^s.bits) i.val
  have hz : Header x z := ⟨⟨h.one,h.lengths,h.labels,h.weights,h.dim⟩,h.zero,h.size⟩
  have pz : Pool.Machine.Stored V v x.pool z :=
    ⟨pool.one,pool.size,pool.base,pool.labels,pool.inj,pool.mem⟩
  obtain ⟨t,pop,pick⟩ := remove_spec hz pz i rfl hq fit
  apply Tally.cpu place.right.right pop.within
  have post := done i t ⟨pick.pool,pick.left,pick.size,pick.reader,pick.mem⟩
  rw [show pc+pivot.size = pc+read.size+Uniform.sample.size+remove.size by
    simp [pivot,Flat.Block.size,add_assoc]] at post
  exact post.mono (by omega) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

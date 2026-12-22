import GraphAlgorithms.Sampled.Online.Loop

namespace GraphAlgorithms.Quantile.Machine.Bucket.Online
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online GraphAlgorithms.Elim
noncomputable section
variable {n p pc H B u q : ℕ} {s : RAMLib.Online.Source} {x y : D} {v : Vec n}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

structure Start (s : RAMLib.Online.Source) (p : ℕ) (v : Vec n) (x : D) : Prop extends Bounds x n where
  zero : x.regs 0 = .inl 0
  dst : x.regs 4 = .inl p
  weights : ∃ q, x.regs 15 = .inl q ∧ q+n ≤ p ∧ Holds x q v
  pos : ∀ i, 0 < v i
  radix : x.regs 5 = .inl (2^s.bits)
  copy : x.regs 17 = .inl (2^s.bits)
  room : p+4*n+3 < 2^s.width

def header : Block := .seq (.op (.alu .wordAdd 4 ![4,2])) (Dense.putWord 2)
def init : Block :=
  .seq setup (.seq header (.seq header (.op (.const 3 (.word 0)))))

theorem init_spec (h : Start s p v x) :
    ∃ z, ExecWithin s.width init x z (35*n+24) ∧ Buffers s p v x 0 (fun i => (i,i)) z := by
  obtain ⟨y,run,ptr,out,keys,tab,total,keep,mem⟩ := setup_spec h.pos h.toBounds h.dst h.weights h.room
  have one := (keep 1 (by decide) (by decide)).trans h.one
  have len := (keep 2 (by decide) (by decide)).trans h.len
  have room := h.room
  let L := leftPtr p n
  let R := rightPtr p n
  have el : L = p+n+1 := rfl
  have er : R = L+n+1 := rfl
  let a := y.set 4 (.inl (p+n))
  let b := (a.write (p+n) (.inl n)).set 4 (.inl L)
  let c := b.set 4 (.inl (L+n))
  let d := (c.write (L+n) (.inl n)).set 4 (.inl R)
  let z := d.set 3 (.inl 0)
  have l : Exec s.width header y b 3 := thenDo 2 (exec_wordAdd out len (by omega)) <|
    Dense.put_spec (s := a) (src := 2) (p := p+n) (v := n) rfl one len (by omega) (by omega)
  have r : Exec s.width header b d 3 :=
    thenDo 2 (exec_wordAdd (u := L) (v := n) rfl (by exact len) (by omega)) <|
    Dense.put_spec (s := c) (src := 2) (p := L+n) (v := n) rfl one len (by omega) (by omega)
  have old (i) (a₁ : i ≠ p+n) (a₂ : i ≠ L+n) : z.mem i = y.mem i := by
    simp [z,d,c,b,a,Data.set,Data.write,Function.update_of_ne a₁,Function.update_of_ne a₂]
  refine ⟨z,(run.seq (thenDo 4 l (thenDo 1 r (exec_word (Nat.two_pow_pos _)))).within).mono
    (by omega),⟨one,len⟩,(keep 0 (by decide) (by decide)).trans h.zero,rfl,rfl,
    (keep 5 (by decide) (by decide)).trans h.radix,ptr,total,
    fun i => (old _ (by omega) (by omega)).trans (keys i),?_,room,h.pos,?_,Function.update_self ..,
    fun _ hi => by omega,fun _ hi => by omega,?_,
    fun i hi => (old _ (by omega) (by omega)).trans (mem i hi)⟩
  · intro i hi; unfold base; exact (old _ (by omega) (by omega)).trans (tab i hi)
  · simp [z,d,c,b,Data.set,Data.write,Function.update_of_ne (show p+n ≠ L+n by omega)]
  intro i hi
  obtain ⟨live,n3,n4,n6⟩ :=
    (show ∀ i : Reg, Saved i → Live i ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 6 by decide) i hi
  simp [z,d,c,b,a,Data.set,Data.write,n3,n4,keep i live n6]

structure Output (p : ℕ) (t : Tape n) (x z : D) : Prop where
  pairs : Pairs p t z
  ptr : z.regs 6 = .inl p
  dst : z.regs 4 = .inl (rightPtr p n)
  keep : ∀ i, Preserved i → z.regs i = x.regs i
  mem : Outside x z p (4*n+3)

def restore : Block := .op (.copy 17 5)

theorem restore_spec (h : Start s p v x) {t : Tape n} (hy : Buffers s p v x n t y) :
    ∃ z, Exec s.width restore y z 1 ∧ Output p t x z := by
  refine ⟨_,exec_copy hy.radix s.fits,⟨hy.header₁,fun i => hy.left i i.isLt,
    hy.header₂,fun i => hy.right i i.isLt⟩,hy.ptr,hy.dst,?_,hy.outside⟩
  intro i hi
  by_cases e : i = 17
  · subst i; exact h.copy.symm
  exact (Function.update_of_ne e _ _).trans (hy.saved i ⟨hi,e⟩)

def generate : Flat.Block 24 := .seq (.cpu init) (.seq loop (.cpu restore))
def time (s : RAMLib.Online.Source) (v : Vec n) (t : Tape n) :=
  (95+2*Tally.unitTime s)*n+7*Elim.Incidence.shortCost v t+27

theorem generate_spec (h : Start s p v x) (range : Range s n δ)
    (place : Flat.Placed s program pc generate)
    (f : Tape n → ℝ) (done : ∀ t z, Output p t x z →
      Tally (Flat.step s program) score (pc+generate.size,z) H B δ
        (u+time s v t) (q+2*n) (f t)) :
    Tally (Flat.step s program) score (pc,x) H B δ u q (∑ t, prob v t * f t) := by
  obtain ⟨y,run,buf⟩ := init_spec h
  apply Tally.cpu place.left run
  apply batch buf range place.right.left f
  intro t w hw
  obtain ⟨z,back,out⟩ := restore_spec h hw
  apply Tally.cpu place.right.right back.within
  have post := done t z out
  rw [show pc+generate.size = pc+init.size+loop.size+restore.size by
    simp [generate,Flat.Block.size,add_assoc]] at post
  exact post.mono (by unfold loopTime time; exact le_of_eq (by ring)) le_rfl

end
end GraphAlgorithms.Quantile.Machine.Bucket.Online

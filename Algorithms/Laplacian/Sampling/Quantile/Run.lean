import Algorithms.Laplacian.Sampling.Quantile.Search
import Algorithms.Matrix.Indexed.GatherScatter
import Algorithms.Matrix.RowMajor.Output

/-! Draw all pairs into two consecutive length-prefixed index arrays. The weight
and ticket arrays may be slices of a larger problem. Only their occupied cells
must precede the scratch space. -/
namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w p q r : ℕ} {s t : D} {a : Input} {b : Bool}

def send (b : Bool) : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,2])) <|
  .seq (Dense.putWord 2) (update (lookup b))

theorem send_spec (h : Bounds s a.n) (dst : s.regs 4 = .inl p)
    (src : s.regs 5 = .inl q) (tape : Holds s q (a.tape b)) (sep : q+a.n ≤ p+a.n)
    (table : b = false → ∃ r, s.regs 6 = .inl r ∧ r+a.n ≤ p+a.n ∧ Holds s r (cdf a.w))
    (total : s.regs 7 = .inr (cum (a.weight b) a.n))
    (room : p+a.n+1+a.n < 2^w) :
    ∃ t, ExecWithin w (send b) s t (3+price a.n) ∧
      t.regs 4 = .inl (p+a.n+1) ∧ t.mem (p+a.n) = .inl a.n ∧
      Indices t (p+a.n+1) (a.pick b) ∧
      (∀ j, Live j → j ≠ 4 → t.regs j = s.regs j) ∧ Outside s t (p+a.n) (a.n+1) := by
  let y := s.set 4 (.inl (p+a.n))
  let z := (y.write (p+a.n) (.inl a.n)).set 4 (.inl (p+a.n+1))
  have add := exec_wordAdd (dst := 4) dst h.len (by omega : p+a.n < 2^w)
  have put := Dense.put_spec (s := y) (src := 2) (p := p+a.n) (v := a.n) rfl h.one h.len
    (by omega : a.n < 2^w) (by omega)
  have saved (i : ℕ) (hi : i ≠ p+a.n) : z.mem i = s.mem i :=
    Function.update_of_ne hi _ _
  have keys (hb : b = false) :
      ∃ r, z.regs 6 = .inl r ∧ r+a.n ≤ p+a.n+1 ∧ Holds z r (cdf a.w) := by
    obtain ⟨r,ptr,le,data⟩ := table hb
    exact ⟨r,ptr,by omega,fun i => (saved _ (by omega)).trans (data i)⟩
  obtain ⟨t,run,out,keep,mem⟩ := phase (s := z) (a := a) (b := b) (q := q) (p := p+a.n+1)
    ⟨h.one,h.len⟩ rfl src (fun j => (saved _ (by omega)).trans (tape j)) (by omega)
    keys total (by omega) room.le
  rw [show 3+price a.n = 1+(2+price a.n) by omega]
  refine ⟨_,add.within.seq (put.within.seq run),keep 4 (by decide),?_,out,?_,?_⟩
  · rw [mem _ (by omega)]
    simp [z,Data.set,Data.write]
  · intro j hj ne
    rw [keep j hj]
    simp [z,y,Data.set,Data.write,ne]
  intro i hi
  exact (mem _ (by omega)).trans (saved _ (by omega))

structure Source (a : Input) (p : ℕ) (s : D) : Prop extends Bounds s a.n where
  dst : s.regs 4 = .inl p
  weights : ∃ q, s.regs 15 = .inl q ∧ q+a.n ≤ p ∧ Holds s q a.w
  first : ∃ q, s.regs 5 = .inl q ∧ q+a.n ≤ p ∧ Holds s q a.u
  second : ∃ q, s.regs 17 = .inl q ∧ q+a.n ≤ p ∧ Holds s q a.v

def program : Block :=
  .seq cumulative <| .seq (.op (.copy 6 4)) <| .seq (send false) <|
  .seq (.op (.copy 5 17)) <| .seq (.op (.alu .toField 7 ![2])) (send true)

def cost (n : ℕ) := 19+n*(35+20*Nat.clog 2 n)

structure Pairs {n : ℕ} (p : ℕ) (z : Elim.Tape n) (s : D) : Prop where
  left : s.mem (p+n) = .inl n
  fst : Indices s (p+n+1) (fun i => (z i).1)
  right : s.mem (p+n+1+n) = .inl n
  snd : Indices s (p+n+1+n+1) (fun i => (z i).2)

abbrev Preserved (i : Reg) := i.val < 3 ∨ 15 ≤ i.val

theorem measured (h : Source a p s) (fit : p+3*a.n+2 < 2^w) :
    ∃ t, ExecWithin w program s t (cost a.n) ∧ Pairs p a.pairs t ∧
      t.regs 6 = .inl p ∧ t.regs 4 = .inl (p+a.n+1+a.n+1) ∧
      (∀ i, Preserved i → t.regs i = s.regs i) ∧ Outside s t p (3*a.n+2) := by
  obtain ⟨q,wp,le,data⟩ := h.weights
  obtain ⟨u,up,su,us⟩ := h.first
  obtain ⟨v,vp,sv,vs⟩ := h.second
  obtain ⟨d,scan,cdfData,total,kd,md⟩ := cumulative_spec h.toBounds h.dst wp data le
    (by omega : p+a.n < 2^w)
  have base := (kd 4 (by decide)).trans h.dst
  have copy := exec_copy (dst := 6) base (by omega : p < 2^w)
  let e := d.set 6 (.inl p)
  have he : Bounds e a.n :=
    ⟨(kd 1 (by decide)).trans h.one,(kd 2 (by decide)).trans h.len⟩
  obtain ⟨f,left,ptr,len,first,kf,mf⟩ := send_spec (a := a) (b := false) (p := p) (q := u)
    he base ((kd 5 (by decide)).trans up) (fun i => (md _ (by omega)).trans (us i))
    (by omega) (fun _ => ⟨p,rfl,le_rfl,cdfData⟩) total (by omega : p+a.n+1+a.n < 2^w)
  have cap := (kf 17 (by decide) (by decide)).trans ((kd 17 (by decide)).trans vp)
  have move := exec_copy (dst := 5) cap (by omega : v < 2^w)
  let g := f.set 5 (.inl v)
  let y := g.set 7 (.inr (a.n : ℝ))
  have hy : Bounds y a.n := ⟨(kf 1 (by decide) (by decide)).trans he.one,
    (kf 2 (by decide) (by decide)).trans he.len⟩
  have cast := exec_toField (s := g) (a := 2) (dst := 7) (i := a.n) hy.len
    (by omega : a.n < 2^w)
  obtain ⟨t,right,ptr',len',second,kt,mt⟩ := send_spec (a := a) (b := true)
    (p := p+a.n+1) (q := v) hy ptr rfl (fun i =>
      (mf _ (by omega)).trans ((md _ (by omega)).trans (vs i))) (by omega)
    (fun e => nomatch e) (by rw [grid a _ le_rfl]; rfl)
    (by omega : p+a.n+1+a.n+1+a.n < 2^w)
  have work : cost a.n = 9*a.n+4+(1+(3+price a.n+(1+(1+(3+price a.n))))) := by
    unfold cost price
    ring
  rw [work]
  refine ⟨_,scan.seq (copy.within.seq (left.seq (move.within.seq (cast.within.seq right)))),
    ⟨(mt _ (by omega)).trans len,fun i => (mt _ (by omega)).trans (first i),len',second⟩,
    (kt 6 (by decide) (by decide)).trans (kf 6 (by decide) (by decide)),ptr',?_,?_⟩
  · intro j hj
    have facts : ∀ j : Reg, Preserved j → Live j ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 7 := by decide
    obtain ⟨live,n4,n5,n6,n7⟩ := facts j hj
    rw [kt j live n4]
    simp [y,g,Data.set,n7,n5,kf j live n4,e,n6,kd j live]
  intro i hi
  exact (mt _ (by omega)).trans ((mf _ (by omega)).trans (md _ (by omega)))

end
end GraphAlgorithms.Quantile.Machine

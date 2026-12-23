module
public import Computation.Random.Online.Pipeline
public import Computation.Random.Online.Simulation.CPU
public import Computation.RAM.AccessFrame

/-! A write-set bound for every prefix of an online program. Ordinary
blocks reuse their existing WritesIn proofs. The draw only changes one
register. A buffer pipeline needs to reserve its own write set plus the
private scratch of one source request. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic Flat

variable {r pc n : ℕ} {s : Source} {p : Program r} {x y : Data r}
  {W : Set ℕ} {c : CPU r}

/-- All transient memory changes lie in W, with no restriction on clock. -/
def Flat.Footprint (s : Source) (p : Program r) (pc : ℕ) (x : Data r) (W : Set ℕ) :=
  ∀ i y, Relation.RelatesInSteps (Move s p) (pc,x) y i → Frame Set.univ W x y.2

namespace Flat.Footprint
theorem next {j : ℕ} (e : step s p (pc,x) = .next (j,y)) (frame : Frame Set.univ W x y)
    (h : Footprint s p j y W) : Footprint s p pc x W := by
  intro i z path
  cases i with
  | zero => rw [← Relation.RelatesInSteps.zero_iff.mp path]; exact Frame.refl _
  | succ i =>
    obtain ⟨u,first,rest⟩ := path.succ'
    simp only [Move,e,Action.next.injEq,reduceCtorEq,false_and,exists_false,or_false] at first
    subst u
    exact frame.trans (h _ _ rest)

theorem halt {v} (e : step s p (pc,x) = .halt v) : Footprint s p pc x W := by
  intro i z path
  cases i with
  | zero => rw [← Relation.RelatesInSteps.zero_iff.mp path]; exact Frame.refl _
  | succ i =>
    obtain ⟨u,first,_⟩ := path.succ'
    simp [Move,e] at first

theorem request {d : Fin r} (e : step s p (pc,x) =
    .draw (fun j => (pc+1,x.set d (.inl j.val))))
    (h : ∀ j : s.Digit, Footprint s p (pc+1) (x.set d (.inl j.val)) W) :
    Footprint s p pc x W := by
  intro i z path
  cases i with
  | zero => rw [← Relation.RelatesInSteps.zero_iff.mp path]; exact Frame.refl _
  | succ i =>
    obtain ⟨u,first,rest⟩ := path.succ'
    simp only [Move,e,reduceCtorEq,false_or,Action.draw.injEq] at first
    obtain ⟨_,j,rfl,rfl⟩ := first
    exact ((Frame.set x d (.inl j.val)).mono (Set.subset_univ _) (Set.empty_subset _)).trans
      (h j _ _ rest)

private theorem exit {f : GenericRAM.Cond real r} {a : Block r}
    (place : Placed s p pc (.loop f a)) (no : f.eval s.width x = some false)
    (tail : Footprint s p (pc+(Block.loop f a).size) x W) : Footprint s p pc x W := by
  obtain ⟨code,fit⟩ := place
  rw [Block.emit] at code
  rw [Block.size] at fit tail
  rw [← Nat.add_assoc pc] at tail
  refine next (branch (b := false) code.head (by omega) (by simp; omega) no) (.refl _) ?_
  exact next (jump code.cons_tail.head (by simp; omega) fit) (.refl _) tail

end Flat.Footprint

/-- Lift a frame bound to any continuation closed under one deterministic
instruction. The index counts the remaining clock, including the CPU prefix. -/
theorem Flat.Placed.cpuPrepend (place : Placed s p pc (.cpu c))
    (run : GenericRAM.Exec s.width c x y n) (writes : WritesIn s.width c x W)
    (P : Flat.State r → ℕ → Prop)
    (next : ∀ {u v j}, step s p u = .next v → Frame Set.univ W u.2 v.2 →
      P v j → P u (j+1))
    {T : ℕ} (tail : P (pc+c.size,y) T) : P (pc,x) (T+n) := by
  refine Cslib.Program.Exec.rec (I := GenericRAM.instructionSet (M := real) s.width r)
    (motive := fun c x y n _ => ∀ {i}, Placed s p i (.cpu c) → WritesIn s.width c x W →
      ∀ {T}, P (i+c.size,y) T → P (i,x) (T+n))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run place writes tail
  · intro x i _ _ T last
    exact last
  · intro o x y e i atOp wr T last
    have ex : GenericRAM.Exec s.width (.op o) x y 1 := .op e
    obtain ⟨u,go,rest⟩ := (atOp.cpu ex).succ'
    rw [Relation.RelatesInSteps.zero_iff.mp rest] at go
    exact next go (wr.frame ex.within) last
  · intro a b _ _ _ j k first _ left right i atSeq wr T last
    rw [Cslib.Program.Code.size,← Nat.add_assoc] at last
    rw [WritesIn,AtOps] at wr
    rw [Nat.add_comm j k,← Nat.add_assoc]
    exact left atSeq.cpuSeq.left wr.1 (right atSeq.cpuSeq.right (wr.2 _ _ first) last)
  · intro t a b x y n e _ ih i atBr wr T last
    rw [WritesIn,AtOps] at wr
    rw [← Nat.add_assoc]
    apply next (atBr.cpuBranch.take e) (.refl _)
    apply ih atBr.cpuBranch.yes (wr.1 e)
    rw [Cslib.Program.Code.size,← Nat.add_assoc,← Nat.add_assoc] at last
    rw [Block.size,Nat.add_right_comm (i+b.size) 2]
    exact last
  · intro t a b x y n e _ ih i atBr wr T last
    rw [WritesIn,AtOps] at wr
    rw [show T+(n+2) = T+1+n+1 by omega]
    exact next (atBr.cpuBranch.skip e) (.refl _)
      (ih atBr.cpuBranch.no (wr.2 e) (next atBr.cpuBranch.past (.refl _) last))
  · intro t a x e i atLoop _ T last
    obtain ⟨code,fit⟩ := atLoop.cpuLoop
    rw [Block.emit] at code
    rw [Block.size] at fit
    rw [Cslib.Program.Code.size,← Nat.add_assoc i] at last
    exact next (branch (x := x) (b := false) code.head (by omega) (by simp; omega) e) (.refl _)
      (next (jump code.cons_tail.head (by simp; omega) fit) (.refl _) last)
  · intro t a x u y n m e go _ left right i atLoop wr T last
    rw [WritesIn,AtOps] at wr
    rw [show T+(n+m+2) = T+m+1+n+1 by omega]
    refine next (atLoop.cpuLoop.enter e) (.refl _) (left atLoop.cpuLoop.body (wr _ .refl e)
      (next atLoop.cpuLoop.back (.refl _) (right atLoop ?_ last)))
    rw [WritesIn,AtOps]
    exact fun z reach => wr z (.head ⟨e,n,go⟩ reach)
  · intro t a x e i atLoop _ T last
    obtain ⟨u,go,rest⟩ := (atLoop.untilCycle.exit e).succ'
    rw [Relation.RelatesInSteps.zero_iff.mp rest] at go
    exact next go (.refl _) last
  · intro t a x u y n m e go _ left right i atLoop wr T last
    rw [WritesIn,AtOps] at wr
    rw [show T+(n+m+2) = T+m+1+n+1 by omega]
    refine next (atLoop.untilCycle.enter e) (.refl _) (left atLoop.untilCycle.body (wr _ .refl e)
      (next atLoop.untilCycle.back (.refl _) (right atLoop ?_ last)))
    rw [WritesIn,AtOps]
    exact fun z reach => wr z (.head ⟨e,n,go⟩ reach)

theorem Flat.Footprint.cpu (place : Placed s p pc (.cpu c)) (run : GenericRAM.Exec s.width c x y n)
    (writes : WritesIn s.width c x W) (tail : Footprint s p (pc+c.size) y W) :
    Footprint s p pc x W :=
  place.cpuPrepend run writes (fun a _ => Footprint s p a.1 a.2 W)
    (fun e fr h => next e fr h) (T := 0) tail

namespace Buffer
open RAMLib.Algebraic
variable {a : Fin 6 ↪ Fin r} {b : ℕ}

theorem fill_footprint (h : Input s a b n x) (place : Placed s p pc (fill a))
    (region : ∀ i < n, b+i ∈ W)
    (tail : ∀ (t : Fin n → s.Digit) z, Prefix s a b x n t z → Flat.Footprint s p (pc+(fill a).size) z W) :
    Flat.Footprint s p pc x W := by
  have room := h.room
  have guard (i) (t : Fin n → s.Digit) (z) (ok : Prefix s a b x i t z) :
      (belowLength (a 0) (a 1)).eval s.width z = some (decide (i < n)) := by
    have le := ok.le
    exact wordLt_eval (by omega) (by omega) ok.idx ((ok.keep 1 (by simp)).trans h.len)
  suffices all : ∀ j i, i+j = n → ∀ (t : Fin n → s.Digit) z, Prefix s a b x i t z →
      Flat.Footprint s p pc z W from
    all n 0 (Nat.zero_add _) (fun _ => 0) x
      ⟨Nat.zero_le _,h.idx,fun _ _ _ _ => rfl,fun _ no => (Nat.not_lt_zero _ no).elim,fun _ _ => rfl⟩
  intro j
  induction j with
  | zero =>
    intro i eq t z ok
    obtain rfl : i = n := eq
    exact Flat.Footprint.exit place ((guard _ t z ok).trans (by simp)) (tail _ _ ok)
  | succ j ih =>
    intro i eq t z ok
    have lt : i < n := by omega
    refine Flat.Footprint.next (place.enter ((guard _ t z ok).trans (by simp [lt]))) (.refl _)
      (Flat.Footprint.request place.body.left.request ?_)
    intro d
    obtain ⟨u,⟨l,_,go⟩,out⟩ := save_spec h ⟨i,lt⟩ t ok d
    refine Flat.Footprint.cpu place.body.right go ?_ ?_
    · rw [save,WritesIn,AtOps]
      refine ⟨writesAt (p := b) (i := i) ?_ ?_ (by omega) (region i lt),
        fun _ _ _ => WritesIn.read rfl⟩
      · simpa [GenericRAM.Data.set] using (ok.keep 2 (by simp)).trans h.base
      simpa [GenericRAM.Data.set] using ok.idx
    have back := Flat.Footprint.next place.back (.refl _) (ih (i+1) (by omega) _ u out)
    simpa only [Block.size,← Nat.add_assoc] using back

/-- Assemble CPU, random table, CPU and halt. All three phases can
reuse the same memory, so the changed-cell count is bounded by the
cardinality of one common write set, plus one source's private space. -/
theorem pipeline_workspace {U T : ℕ} {d : CPU r} (W : Finset ℕ)
    (exec : GenericRAM.ExecWithin s.width c x y U) (writes : WritesIn s.width c x ↑W)
    (h : Input s a b n y) (region : ∀ i < n, b+i ∈ W)
    (fit : (pipeline c a d).size < 2^s.width) (out : Fin r)
    (done : ∀ (t : Fin n → s.Digit) z, Prefix s a b y n t z →
      ∃ u, GenericRAM.ExecWithin s.width d z u T ∧ WritesIn s.width d z ↑W ∧
        real.validMove s.width (u.regs out) = true) (clock : ℕ) :
    Workspace s ((pipeline c a d).program out) (0,x) clock (W.card+s.cost) := by
  let prog := (pipeline c a d).program out
  have place := Placed.top (s := s) (pipeline c a d) out fit
  have safe : Flat.Footprint s prog 0 x ↑W := by
    obtain ⟨j,_,go⟩ := exec
    apply Flat.Footprint.cpu place.left.left go writes
    apply fill_footprint h place.left.right region
    intro t z hz
    obtain ⟨u,⟨l,_,last⟩,allowed,valid⟩ := done t z hz
    have stop := Flat.Footprint.halt (W := (↑W : Set ℕ))
      ((pipeline c a d).halt (s := s) out fit valid)
    have suffix := place.right
    rw [zero_add] at suffix
    simpa only [after,Block.size,zero_add] using Flat.Footprint.cpu suffix last allowed stop
  refine ⟨W.card,s.cost,le_rfl,fun i _ z path => ⟨W,le_rfl,safe i z path⟩,?_⟩
  intro j le z hz u e
  obtain ⟨q,eq,V,size,frame⟩ := WordSpace.space hz e
  change some (Words.start 0 1 s.bits) = some q at eq
  cases eq
  exact ⟨V,size.trans le,frame⟩

end Buffer

end RAMLib.Online

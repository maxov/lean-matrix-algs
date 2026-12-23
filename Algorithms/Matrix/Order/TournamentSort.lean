import Computation.Memory.Scratch
import Algorithms.Matrix.Order.TournamentExtract

namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n w q p i j k : ℕ} {x : Keys} {s d e : D} {t a r : Table}

def ascend : Block := .seq matchAt (.op (.alu .wordDiv 8 ![8,9]))
def repair : Block := .loop (belowLength 0 8) ascend

theorem repair_spec (hk : k ≤ n) (data : Stored x n q s) (h : Repairing x w n q p s k i d) :
    ∃ e, ExecWithin w repair d e (depth i*19+2) ∧ Sorted x w n q p s k e := by
  have room := h.room
  have er : rankBase p n = p+n+1 := rfl
  have et : treeBase p n = rankBase p n+n := rfl
  have step (j u) (g : Repairing x w n q p s k j u) (pos : 0 < j) :
      ∃ l e, ExecWithin w ascend u e 17 ∧ Repairing x w n q p s k l e ∧ depth l < depth j := by
    obtain ⟨t,done,ok⟩ := g.partialTree
    have lt := g.bound
    obtain ⟨v,run,head,cur,idx,nodes,rest⟩ := match_spec g.toHeader (g.toEnv.stored data)
      done.tree pos lt (by omega) g.pos
    rw [min_eq_left pos] at nodes
    have up := exec_wordDiv (dst := 8) cur head.two (by omega : j < 2^w) head.wide (by decide)
    obtain ⟨a,r,b,out,rank⟩ := done.output
    refine ⟨j/2,_,run.seq up.within,
      ⟨(g.toEnv.keep head rest).cursor _,idx.trans g.idx,rfl,by omega,_,
        ⟨nodes,a,r,b.play lt,?_,?_⟩,ready_play ok⟩,by rw [depth_step pos.ne']; omega⟩
    · intro l hl
      exact (rest _ (by omega)).trans (out _ hl)
    · intro l hl
      have := b.bound l hl
      exact (rest _ (by omega)).trans (rank _ hl)
  obtain ⟨j,e,run,g,stop⟩ := descend (body := ascend) (b := 17) 0 8 (Nat.two_pow_pos w)
    depth (Repairing x w n q p s k)
    (fun _ _ a => ⟨a.zero,a.pos,a.bound.trans (by omega)⟩) h step
  have eq : j = 0 := by omega
  subst j
  exact ⟨_,run,g.toEnv,g.idx,g.partialTree⟩

def sort : Block := .seq build (.loop (belowLength 3 2) (.seq extract repair))

def sortTime (n : ℕ) := 25*n+11 + (n*(11 + ((Nat.log 2 n+1)*19+2)+2)+2)

theorem sort_bound (n : ℕ) : sortTime n = 13 + 59*n + 19*(n*Nat.log 2 n) := by
  unfold sortTime
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, ← Nat.mul_assoc]
  rw [Nat.mul_assoc 19 n _]
  omega

structure Ranks (p : ℕ) (π : Equiv.Perm (Fin n)) (d : D) : Prop where
  vertex : ∀ i : Fin n, d.mem (p+i.val) = .inl (π i).val
  rank : ∀ i : Fin n, d.mem (rankBase p n+i.val) = .inl (π.symm i).val

theorem sort_keep {t : D} (run : ExecWithin w sort s t (sortTime n)) (j : Reg)
    (hj : 17 ≤ j.val) : t.regs j = s.regs j :=
  (Frame.registers run {i | i.val < 17} (by decide)).reg j hj.not_gt

theorem sort_spec {v : Vec n} (h : Input w n q p s) (data : Holds s q v) :
    ∃ d, ExecWithin w sort s d (sortTime n) ∧ Env w n q p s d ∧
      ∃ π : Equiv.Perm (Fin n), Monotone (v ∘ π) ∧ Ranks p π d := by
  let x : Keys := fun i => if hi : i < n then v ⟨i,hi⟩ else 0
  have read : Stored x n q s := by
    intro j hj
    simpa [x,hj] using data ⟨j,hj⟩
  obtain ⟨u,init,base⟩ := build_spec h read
  have room := h.room
  have step (k d) (g : Sorted x w n q p s k d) (hk : k < n) :
      ∃ e, ExecWithin w (.seq extract repair) d e (11+((Nat.log 2 n+1)*19+2)) ∧
        Sorted x w n q p s (k+1) e := by
    obtain ⟨i,a,run,next⟩ := extract_spec g hk
    obtain ⟨e,up,ok⟩ := repair_spec hk read next
    have := Nat.log_mono_right (b := 2) next.bound.le
    exact ⟨_,(run.within.seq up).mono (by unfold depth; split <;> omega),ok⟩
  obtain ⟨d,run,g⟩ := scan 3 2 (by omega : n < 2^w) (Sorted x w n q p s)
    (fun _ _ l => ⟨l.idx,l.len⟩) base step
  obtain ⟨t,done,_⟩ := g.done
  obtain ⟨a,r,b,out,rank⟩ := done.output
  obtain ⟨π,mono,order,inv⟩ := b.permutation
  refine ⟨_,init.seq run,g.toEnv,π,?_,fun j => by rw [out _ j.isLt,order],?_⟩
  · simpa [x,Function.comp_def] using mono
  · intro j
    have eq := order (π.symm j)
    rw [π.apply_symm_apply] at eq
    have cell := rank _ (π.symm j).isLt
    rwa [eq,inv] at cell


end
end MatrixAlgorithms.Tournament

import Algorithms.Graph.Electrical.Probe.Inverse

namespace GraphAlgorithms.Electrical.Probe
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m q w p : ℕ} {s t : D} {G : Graph n m} {A Y : Mat q n} {c : Vec m}

def point : Block :=
  .seq (.op (.copy 5 12)) <| .seq (.op (.copy 12 14)) <| .seq (.op (.copy 17 14)) <|
  .seq (.op (.alu .wordMul 2 ![14,14])) <| .seq (.op (.alu .wordAdd 6 ![4,2])) <|
  .seq (.op (.alu .wordAdd 4 ![6,2])) <| .seq (.op (.copy 13 4)) <|
  .seq (.op (.copy 14 20)) (.op (.alu .wordMul 2 ![20,12]))

theorem point_spec (h : Layout n m q s) (space : Space n m q w) :
    ∃ t, Exec w point s t 9 ∧ Dense.Pointers t (data m) (inv n m q) (solved n m q) q n n ∧
      t.regs 13 = .inl (solved n m q) ∧ t.regs 14 = .inl (q*n) ∧ t.mem = s.mem := by
  have a := space.solve
  have b := space.output
  unfold result solved inv at b
  unfold Elimination.scratch at a
  have nf : n < 2^w := by omega
  have df : data m < 2^w := by unfold start caps at b; omega
  unfold point
  refine ⟨_,thenDo 8 (exec_copy h.vec df) <|
    thenDo 7 (exec_copy (by exact h.dim) nf) <| thenDo 6 (exec_copy (by exact h.dim) nf) <|
    thenDo 5 (exec_wordMul (i := n) (j := n) (by exact h.dim) (by exact h.dim) nf nf (by omega)) <|
    thenDo 4 (exec_wordAdd (u := start n m q) (v := n*n) (by exact h.dest) rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := inv n m q) (v := n*n) rfl rfl (by omega)) <|
    thenDo 2 (exec_copy (n := solved n m q) rfl (by unfold solved inv; omega)) <|
    thenDo 1 (exec_copy (n := q*n) (by exact h.area) (by omega))
      (exec_wordMul (i := q*n) (j := n) (by exact h.area) rfl (by omega) nf space.loop),
    ⟨⟨h.one,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

structure Batch (G : Graph n m) (A : Mat q n) (c : Vec m) (s : D) : Prop where
  input : Stored G A c s
  values : Holds s (solved n m q) (flat (A * P G))
  zero : s.regs 0 = .inl 0
  dest : s.regs 13 = .inl (result n m q)
  dim : s.regs 17 = .inl n
  base : s.regs 4 = .inl (solved n m q)
  count : s.regs 22 = .inl q
  cap : s.regs 21 = .inl (caps n m q)

def solveBatch : Block :=
  .seq setup <| .seq locate <| .seq point (zeroScatter Dense.term)

def solveTime (n m q : ℕ) := setupTime n m + (18+(9+(4*(q*n)+q*n*n*20+7)))

theorem solve_spec (hq : 0 < q) (zero : s.regs 0 = .inl 0)
    (h : Stored G A c s) (space : Space n m q w) :
    ∃ t, Exec w solveBatch s t (solveTime n m q) ∧ Batch G A c t := by
  obtain ⟨a,init,z,g,ready⟩ := setup_spec hq zero h space
  obtain ⟨d,loc,u,mem⟩ := locate_spec z g space
  obtain ⟨e,move,v,cur,len,eq⟩ := point_spec u space
  have same := eq.trans mem
  have first : start n m q ≤ solved n m q := by unfold solved inv; omega
  have left : data m+q*n ≤ start n m q := by unfold start caps; omega
  have nf : n < 2^w := by have := space.solve; unfold Elimination.scratch at this; omega
  obtain ⟨t,run,_,ys,dest,frame⟩ := product_spec (A := A) (B := P G) v cur len
    (fun i => (congrFun same _).trans (g.probes.data i))
    (fun i => (congrFun same _).trans (ready i)) space.rows (le_trans left first) le_rfl nf nf
    (by have := space.output; unfold result at this; omega) space.loop
  have all : Exec w solveBatch s t (solveTime n m q) := init.seq (loc.seq (move.seq run))
  refine ⟨_,all,g.keep ?_,ys,(Frame.saved all.within 0 (by decide)).trans zero,dest,
    (frame.reg _ (by decide)).trans v.cols,(frame.reg _ (by decide)).trans v.out,
    ((frame.reg 22 (by decide)).trans (Frame.saved move.within 22 (by decide))).trans u.count,
    ((frame.reg 21 (by decide)).trans (Frame.saved move.within 21 (by decide))).trans u.cap⟩
  intro i hi
  exact (frame.mem _ (fun a => Nat.not_le_of_lt (lt_of_lt_of_le hi first) a.1)).trans (congrFun same _)

end
end GraphAlgorithms.Electrical.Probe

import Algorithms.Graph.Electrical.Probe.Input

namespace GraphAlgorithms.Electrical.Probe
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m q w p : ℕ} {s t : D} {G : Graph n m} {A Y : Mat q n} {c : Vec m}

def setup : Block :=
  .seq locate <| .seq (LapMatrix.build true) <|
  .seq (.seq (.op (.alu .wordMul 2 ![14,14])) <| .seq (.op (.copy 5 4))
    (.op (.alu .wordAdd 6 ![5,2]))) Elimination.inverse

def setupTime (n m : ℕ) := 18+(LapMatrix.cost true n m+(3+Elimination.invTime n))

theorem setup_spec (hq : 0 < q) (zero : s.regs 0 = .inl 0)
    (h : Stored G A c s) (space : Space n m q w) :
    ∃ t, Exec w setup s t (setupTime n m) ∧ t.regs 0 = .inl 0 ∧
      Stored G A c t ∧ Holds t (inv n m q) (flat (P G)) := by
  obtain ⟨a,init,g,mem⟩ := locate_spec zero h space
  have hu := h.keep (t := a) (fun _ _ => congrFun mem _)
  have sp : Elimination.Space w n (start n m q) (inv n m q) := ⟨le_rfl,space.solve⟩
  have fit : start n m q+n*n < 2^w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) sp.room
  have hn : n ≤ q*n := by simpa using Nat.mul_le_mul_right n hq
  have tab : Edges.Table G (A ⟨0,hq⟩) w 1 (COO.columns m) (COO.weights m)
      (data m) (start n m q) a := by
    refine ⟨g.toPointers,hu.edges,?_,?_,?_,?_,?_,by omega⟩
    · intro i
      simpa using cell (A := A) hu.probes.data ⟨0,hq⟩ i
    all_goals unfold start caps data COO.height COO.weights COO.columns; omega
  obtain ⟨d,run,u,dim,mat,rest⟩ := LapMatrix.build_spec true tab g.dim fit
  rw [show Matrix.diagonal (LapMatrix.shift true (A ⟨0,hq⟩)) = 1 by
    simp [LapMatrix.shift]] at mat
  have place : ∃ b : D, Exec w (show Block from .seq (.op (.alu .wordMul 2 ![14,14])) <|
      .seq (.op (.copy 5 4)) (.op (.alu .wordAdd 6 ![5,2]))) d b 3 ∧
      Elimination.Input n (start n m q) (inv n m q) b ∧ b.mem = d.mem := by
    exact ⟨_,thenDo 2 (exec_wordMul dim dim sp.fits.1 sp.fits.1 sp.fits.2.1) <|
      thenDo 1 (exec_copy (by exact u.ptr.dest) u.fit)
        (exec_wordAdd (u := start n m q) (v := n*n) rfl rfl fit),
      ⟨⟨u.ptr.one,rfl⟩,rfl,rfl,dim⟩,rfl⟩
  obtain ⟨b,point,args,same⟩ := place
  obtain ⟨t,solve,out,frame⟩ := Elimination.inverse_spec (A := 1+G.lap) sp args
    (fun i => (congrFun same _).trans (mat i))
  have all : Exec w setup s t (setupTime n m) := init.seq (run.seq (point.seq solve))
  refine ⟨_,all,(Frame.saved all.within 0 (by decide)).trans zero,hu.keep ?_,out.data⟩
  intro j hj
  exact (frame _ (.inl (by unfold inv; omega))).trans
    ((congrFun same _).trans (rest _ (.inl hj)))

end
end GraphAlgorithms.Electrical.Probe

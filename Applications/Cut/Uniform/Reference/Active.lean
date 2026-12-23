import Applications.Cut.Uniform.Reference.Position

/-! Interface between a live game state and its solver calls. Only
states with remaining labels require a new numerical transition. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms SparseTests RAMLib RAMLib.Registers RAMLib.Online.Flat RealCut
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)}

abbrev Active (b : Board n m (Fin q) (Fin k)) :=
  {a : PricedState.State n m (Fin q) (Labels b) // a.labels ≠ []}

theorem active (ne : b.is ≠ []) : (b.startState ne).labels ≠ [] := by
  apply List.length_pos_iff.mp
  simp only [startState,Tape.initial,List.length_finRange,rounds]
  have size := List.length_pos_iff.mpr ne
  have lo : 0 < b.K := lt_of_lt_of_le zero_lt_one b.lower
  have lg := Nat.clog_pos (by decide : 1 < 2) (show 1 < 2*(tests (List.finRange m) b.is).length by
    simp only [tests,List.length_append,List.length_map]
    omega)
  exact Nat.ceil_pos.mpr (by positivity)

def opening (b : Board n m (Fin q) (Fin k)) (ne : b.is ≠ []) : Active b :=
  ⟨b.startState ne,active ne⟩

structure Assembled (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b) : Prop where
  held : Position p w y.2 b σ.val
  ret : y.1 = y.2.regs 8
  arrays : Assembly.Output b σ.val (rateBase n m k p) (view (localReg 1) y.2)

structure Pending (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b)
    : Prop extends Assembled p w y b σ where
  wide : ticketWidth n ≤ w
  input : Cslib.GenericRAM.OutputsSlice y.2.mem (Assembly.front n m (rateBase n m k p))
    (b.initialJob σ.val (precision n) (copies n) (tickets n)).front

theorem Loaded.pending (h : Loaded p w y b) : Pending p w y b (b.opening h.ne) :=
  ⟨⟨h.position h.fit,h.ret,h.arrays⟩,h.wide,h.input⟩

variable {σ : Active b}

theorem Assembled.keep {z : Exit 25} (h : Assembled p w y b σ) (ret : z.1 = z.2.regs 8)
    (fr : Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) z.2)
      (rateBase n m k p+m+m+n)) : Assembled p w z b σ := by
  let a := rateBase n m k p
  have keep (j) (hj : j < a+m+m+n) : z.2.mem j = y.2.mem j := fr.low j hj
  obtain ⟨gap,base⟩ := h.held.regions
  refine ⟨h.held.replace fr.tests fr.coord (fun j hj => keep j (by omega)) ?_ ?_,ret,?_,?_,?_⟩
  · exact fun i => (keep (Owners.limit n m k+i.val) (by omega)).trans (h.held.incumbent i)
  · intro i
    have hi : i.val < m+q := i.isLt
    exact (keep (p+n+COO.width m+m+i.val) (by omega)).trans (h.held.weights i)
  · exact fun i => (keep (a+i.val) (by omega)).trans (h.arrays.scaled i)
  · exact fun i => (keep (a+m+i.val) (by omega)).trans (h.arrays.weights i)
  exact fun i => (keep (a+m+m+i.val) (by omega)).trans (h.arrays.degree i)

end UniformCut.RAM.Numerical.Board

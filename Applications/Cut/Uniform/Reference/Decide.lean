import Applications.Cut.Uniform.Reference.Playing

/-! Return the pointer to the better mask under the original capacities.
Ties retain the incumbent, as in the clipping theorem. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms SparseTests RAMLib RAMLib.Registers RAMLib.Online.Flat RAMLib.Algebraic
open Sides Cslib.GenericRAM.Algebraic
variable {n m k q w p : ℕ} {b : Board n m (Fin q) (Fin k)} {s : Data 25}
    {a : CurrentState b}
local notation "R" => Owners.limit n m k
local notation "V" => p+n+COO.weights m

def compareMasks (n m k p : ℕ) : CPU 25 :=
  let v := p+n+COO.weights m
  let r := Owners.limit n m k
  .seq (evaluate n m k p v r) <| .seq (.op (.copy 24 19)) <|
  .seq (evaluate n m k p v p) <| .branch (.test .lt ![19,24])
    (.op (.const 8 (.word p))) (.op (.const 8 (.word r)))

def compareTime (n m : ℕ) := 2*(17*m+9*n+26)+4

theorem Position.originalWeights (h : Position p w s b a) :
    Holds (view (localReg 1) s) (V) b.G.weight := by
  obtain ⟨triples,_⟩ := MatrixAlgorithms.split (s := view (localReg 1) s) (l := COO.triplesEnc.encode b.G.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) h.original
  exact (COO.unpack_arrays (s := view (localReg 1) s) (A := b.G.coords) triples).2.weight

theorem Position.compare (h : Position p w s b a) :
    ∃ t, Cslib.GenericRAM.ExecWithin w (compareMasks n m k p) s t (compareTime n m) ∧
      ∃ j : ℕ, t.regs 8 = .inl j ∧ j+n ≤ 2^w ∧
        Holds (view (localReg 1) t) j (Cut.indicator (b.winner a).val.toFinset) := by
  obtain ⟨gap,high⟩ := h.regions
  have room := h.room
  have hv : (V)+m ≤ rateBase n m k p := by unfold COO.width COO.height at high; omega
  obtain ⟨u,⟨i,hi,go⟩,first,mem,_,num,ptr,_⟩ := h.evaluate (S := a.X)
    b.G.nonneg h.originalWeights h.incumbent hv (by omega)
  let d := u.set 24 (.inr (value (List.finRange n) (List.finRange m) b.G.weight b.G.src b.G.dst a.X))
  have copy := exec_realCopy (w := w) (b := 24) first
  have old : Position p w d b a := h.keep num ptr (fun i _ => congrFun mem i)
  obtain ⟨v,⟨j,hj,run⟩,last,same,_,_,_,saved⟩ := old.evaluate (S := b.F)
    b.G.nonneg old.originalWeights old.fallback hv (by omega)
  have test := lt_eval w last (a := 19) (b := 24) (saved.trans rfl)
  let score := value (List.finRange n) (List.finRange m) b.G.weight b.G.src b.G.dst
  by_cases better : score a.X ≤ score b.F
  · have no : ¬ score b.F < score a.X := not_lt.mpr better
    refine ⟨v.set 8 (.inl (R)),⟨i+(1+(j+(1+2))),by unfold compareTime; omega,
      go.seq (copy.seq (run.seq (.branch_neg (test.trans
        (show some (decide (score b.F < score a.X)) = some false by simp [no]))
        (exec_word (by omega : (R) < 2^w)))))⟩,R,rfl,by omega,?_⟩
    rw [winner,Clipping.choose,ite_eq_left better]
    exact fun i => (congrFun same _).trans (old.incumbent i)
  have yes := lt_of_not_ge better
  refine ⟨v.set 8 (.inl p),⟨i+(1+(j+(1+1))),by unfold compareTime; omega,
    go.seq (copy.seq (run.seq (.branch_pos (test.trans
      (show some (decide (score b.F < score a.X)) = some true by simp [yes]))
      (exec_word (by omega : p < 2^w)))))⟩,p,rfl,by omega,?_⟩
  rw [winner,Clipping.choose,ite_eq_right better]
  exact fun i => (congrFun same _).trans (old.fallback i)

end UniformCut.RAM.Numerical.Board

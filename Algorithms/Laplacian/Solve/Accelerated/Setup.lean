import Algorithms.Laplacian.Solve.Accelerated.Factor
import Algorithms.Matrix.Workspace.Fit
import Computation.Record.Prefix

/-! Assemble the elimination request in a private region from a graph
at address zero. Charge the graph copy, initialization of both zero
vectors and all precision, replication and tape parameters. -/
noncomputable section
namespace GraphAlgorithms.Elim.Accelerated
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Algebraic.Record.Prefix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open Incidence Incidence.Machine

variable {n m w v h K lo hi : ℕ} {G : Graph n m} {s : Data real 7}

def zeroEntries (n : ℕ) : Code real 7 :=
  .seq (.seq (.op (.const 2 (.word n))) (.op (.const 6 (.rational 0)))) (alloc 4 2 5 1 6)

private theorem zero_spec (wide : hi < 2^w) (fit : n < 2^w) :
    Writes s w lo hi (zeroEntries n) (List.ofFn (fun _ : Fin n => Sum.inr (α := ℕ) (0:ℝ)))
      (4*n+5) := by
  intro p d low room input ptr
  rw [List.length_ofFn] at room ⊢
  let a := (d.set 2 (.inl n)).set 6 (.inr 0)
  have start : Exec w _ d a 2 := (exec_word (dst := 2) fit).seq (exec_zero (dst := 6))
  obtain ⟨t,run,_,pos,_,data,frame⟩ := alloc_spec (s := a) (ptr := 4) (len := 2)
    (limit := 5) (one := 1) (value := 6) (v := .inr 0) (n := n) ptr rfl input.one rfl
    (by omega : p+n < 2^w) rfl (by decide) (by decide) (by decide)
  have rest (j) (hj : j < p ∨ p+n ≤ j) : t.mem j = d.mem j :=
    frame.mem j (by simp only [Set.mem_Ico]; omega)
  refine ⟨_,(start.seq run).within.mono (by omega),
    ⟨(frame.reg 1 (by simp)).trans input.one,fun j hj => (rest j (by omega)).trans (input.low j hj)⟩,
    pos,?_,rest⟩
  intro i hi
  simpa using data i (by simpa using hi)

def zeroVector (n : ℕ) : Code real 7 := .seq (word n) (zeroEntries n)

private theorem zeroVector_spec (wide : hi < 2^w) (fit : n < 2^w) :
    Writes s w lo hi (zeroVector n) (vectorEnc.encode (List.ofFn (0 : Vec n))) (3+(4*n+5)) := by
  rw [vector_cells]
  exact (word_spec wide fit).seq (zero_spec wide fit)

def factorSetup (h n m K : ℕ) : Code real 7 :=
  let r := logCopies n K
  build (h+24) <| .seq
    (.seq (.seq (.seq (copy 0 (3*m+3)) (zeroVector n)) (zeroVector n)) (word 0))
    (.seq (word r) (.seq (word (Discrete.alphabet n m r K)) (word (Discrete.limit n m r K))))

def setupCost (n m : ℕ) := 21*m+8*n+57

theorem factorSetup_spec (hw : factorRoom n m K w) (room : h+24+2^w ≤ 2^v)
    (graph : OutputsSlice s.mem 0 G.cells) (sep : 3*m+3 ≤ h) :
    ∃ t, ExecWithin v (factorSetup h n m K) s t (setupCost n m) ∧
      OutputsSlice t.mem (h+24) (factorInput G K) ∧
      ∀ j, j < h+24 ∨ poolStart h n m K ≤ j → t.mem j = s.mem j := by
  let r := logCopies n K
  let a := Laplacian.problem G 0 0
  obtain ⟨_,space,large,_⟩ := Stream.width_limits hw
  obtain ⟨wide,_,_,_⟩ := Radix.space a r space
  have front := front_before G K
  have bound := pool_fit G hw
  have fits : h+24+(factorInput G K).length < 2^v := by omega
  have hn : n < 2^v := by rw [factorInput_length] at fits; omega
  have endAt : Discrete.limit n m (logCopies n K) K < 2^v := by
    unfold Discrete.count at bound
    omega
  have setup : Writes s v (h+24) (h+24+(factorInput G K).length)
      (.seq (.seq (.seq (.seq (copy 0 (3*m+3)) (zeroVector n)) (zeroVector n)) (word 0))
        (.seq (word r) (.seq (word (Discrete.alphabet n m r K)) (word (Discrete.limit n m r K)))))
      (factorInput G K) (7*(3*m+3)+6+(3+(4*n+5))+(3+(4*n+5))+3+(3+(3+3))) :=
    ((((copy_spec fits (by omega) (by omega) (Graph.cells_length G) graph
      (Workspace.triples_valid G.coords hn hn (by omega))).seq (zeroVector_spec fits hn)).seq
      (zeroVector_spec fits hn)).seq (word_spec fits (Nat.two_pow_pos v))).seq
      ((word_spec fits (by omega : r < 2^v)).seq
        ((word_spec fits (by unfold r; omega : Discrete.alphabet n m r K < 2^v)).seq (word_spec fits endAt)))
  obtain ⟨t,run,out,frame⟩ := build_spec setup (by omega) le_rfl fits
  exact ⟨_,run.mono (by unfold setupCost; omega),out,fun j hj =>
    frame j (by unfold poolStart at hj; omega)⟩

end GraphAlgorithms.Elim.Accelerated

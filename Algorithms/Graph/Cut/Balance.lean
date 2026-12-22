import Algorithms.Graph.Energy.Work

/-! The energy scan already leaves the cut capacity in register 4. Scan the membership
vector once for its cardinality, retaining that capacity. No additional input is required. -/
namespace GraphAlgorithms.Cut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Scan
noncomputable section
open MatrixAlgorithms (D Block)
variable {n m : ℕ}

def initCount : Block :=
  .seq (.op (.load 1 5)) (.seq (.op (.const 2 (.word 0))) (.op (.const 7 (.rational 0))))

def countStep : Block :=
  .seq (loadAt 8 10 6 2) (.seq (.op (.alu .add 7 ![7,8])) (.op (.alu .wordAdd 2 ![2,3])))

def total (S : Finset (Fin n)) (i : ℕ) :=
  ∑ j ∈ Finset.range i, if h : j < n then indicator S ⟨j,h⟩ else 0

theorem total_eq (S : Finset (Fin n)) : total S n = (S.card : ℝ) := by
  rw [← sum_indicator, total, ← Fin.sum_univ_eq_sum_range]
  simp

structure CountInv (G : Graph n m) (S : Finset (Fin n)) (i : ℕ) (d : D) : Prop extends Header n i d where
  mem : OutputsSlice d.mem 0 (membership G S).cells
  cap : d.regs 4 = .inr (capacity G S)
  base : d.regs 6 = .inl (m*3+2)
  acc : d.regs 7 = .inr (total S i)

theorem vertexCount (a : EnergyInput) : a.cells[a.m*3+1]? = some (.inl a.n) := by
  change (((encList EnergyInput.triple).encode a.edges) ++
    (encList encReal).encode (List.ofFn a.x))[a.m*3+1]? = _
  rw [List.getElem?_append_right (by rw [a.extent]), a.extent, Nat.sub_self]
  simp

theorem count_start {G : Graph n m} {S : Finset (Fin n)} {d : D} {w : ℕ}
    (fit : m*3+1+(n+1) ≤ 2^w) (h : Energy.Inv (membership G S) m d) :
    ∃ t, Exec w initCount d t 3 ∧ CountInv G S 0 t := by
  have len : d.mem (m*3+1) = .inl n := cell h.mem (vertexCount (membership G S))
  have cap : d.regs 4 = .inr (capacity G S) := by
    exact h.acc.trans (congrArg Sum.inr ((membership G S).complete.trans (energy_eq_capacity _ _)))
  have load := exec_read (dst := 1) h.cursor len (by omega : m*3+1 < 2^w)
    (decide_eq_true (show n < 2^w by omega))
  refine ⟨_, load.seq ((exec_word (dst := 2) (Nat.two_pow_pos w)).seq
    (exec_zero (dst := 7))), ⟨Nat.zero_le _, h.zero, rfl, rfl, h.one⟩, h.mem, cap, h.base, ?_⟩
  simp [Data.set, total]

theorem count_next {G : Graph n m} {S : Finset (Fin n)} {w : ℕ} (fit : m*3+1+(n+1) ≤ 2^w)
    (i : ℕ) (d : D) (h : CountInv G S i d) (hi : i < n) :
    ∃ t, ExecWithin w countStep d t 4 ∧ CountInv G S (i+1) t := by
  let j : Fin n := ⟨i,hi⟩
  have val : d.mem (m*3+2+i) = .inr (indicator S j) := by
    exact cell h.mem ((membership G S).vertex j)
  have load := exec_loadFieldAt (dst := 8) (tmp := 10) h.base h.idx
    (by omega : m*3+2+i < 2^w) val
  refine ⟨_, (load.seq ((exec_add (dst := 7) (a := 7) (b := 8) (x := total S i)
    (y := indicator S j) (by exact h.acc) rfl).seq
    (exec_wordAdd (dst := 2) (a := 2) (b := 3) (u := i) (v := 1)
      (by exact h.idx) (by exact h.one) (by omega)))).within,
    ⟨hi, h.zero, h.len, rfl, h.one⟩, h.mem, h.cap, h.base, ?_⟩
  rw [show total S (i+1) = total S i + indicator S j by
    simp [total, Finset.sum_range_succ, hi, j]]
  rfl

def tally : Block :=
  .seq Energy.setup <| .seq (.loop test Energy.body) <|
  .seq initCount (.loop test countStep)

theorem tally_spec (G : Graph n m) (S : Finset (Fin n)) {w : ℕ} {s : D} (hs : Energy.entry w (membership G S) s) :
    ∃ d, ExecWithin w tally s d (17*m + 6*n + 15) ∧ CountInv G S n d := by
  have fit := hs.2.1
  rw [EnergyInput.size] at fit
  change m*3+1+(n+1) ≤ 2^w at fit
  obtain ⟨x, setup, hx, _⟩ := Energy.setup_spec w (membership G S) s hs
  obtain ⟨y, edges, hy, _⟩ := Energy.loop_done w (membership G S) x hx
  obtain ⟨z, start, hz⟩ := count_start (G := G) (S := S) fit hy
  obtain ⟨d, vertices, hd⟩ := scan 2 1 (by omega : n < 2^w) (CountInv G S)
    (fun _ _ h => ⟨h.idx, h.len⟩) hz (count_next fit)
  refine ⟨d, (setup.seq (edges.seq (start.within.seq vertices))).mono ?_, hd⟩
  simp only [membership]
  omega

end
end GraphAlgorithms.Cut

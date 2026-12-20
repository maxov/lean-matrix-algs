import GraphAlgorithms.Energy

/-! The energy scan already leaves the cut capacity in register 4. Scan the membership
vector once for its cardinality, retaining that capacity. No additional input is required. -/
namespace GraphAlgorithms.Cut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Scan
noncomputable section

def initCount : Block :=
  .seq (.op (.load 1 5)) (.seq (.op (.const 2 (.word 0))) (.op (.const 7 (.rational 0))))

def countStep : Block :=
  .seq (loadAt 8 10 6 2) (.seq (.op (.alu .add 7 ![7,8])) (.op (.alu .wordAdd 2 ![2,3])))

def total (a : Instance) (i : ℕ) :=
  ∑ j ∈ Finset.range i, if h : j < a.n then indicator a.side ⟨j,h⟩ else 0

theorem total_eq (a : Instance) : total a a.n = (a.side.card : ℝ) := by
  rw [← sum_indicator, total, ← Fin.sum_univ_eq_sum_range]
  simp

structure CountInv (a : Instance) (i : ℕ) (d : D) : Prop extends Header a.n i d where
  mem : d.mem = (initial (input a).cells).mem
  cap : d.regs 4 = .inr (capacity a.graph a.side)
  base : d.regs 6 = .inl (a.m*3+2)
  acc : d.regs 7 = .inr (total a i)

theorem vertexCount (a : EnergyInput) : a.cells[a.m*3+1]? = some (.inl a.n) := by
  change (((encList EnergyInput.triple).encode a.edges) ++
    (encList encReal).encode (List.ofFn a.x))[a.m*3+1]? = _
  rw [List.getElem?_append_right (by rw [a.extent]), a.extent, Nat.sub_self]
  simp

theorem count_start {a : Instance} {d : D} {w : ℕ}
    (fit : a.m*3+1+(a.n+1) ≤ 2^w) (h : Energy.Inv (input a) a.m d) :
    ∃ t, Exec w initCount d t 3 ∧ CountInv a 0 t := by
  have len : d.mem (a.m*3+1) = .inl a.n := by rw [h.mem]; exact cell (vertexCount (input a))
  have cap : d.regs 4 = .inr (capacity a.graph a.side) := by
    exact h.acc.trans (congrArg Sum.inr ((input a).complete.trans (energy_eq_capacity _ _)))
  have load := exec_read (dst := 1) h.cursor len (by omega : a.m*3+1 < 2^w)
    (decide_eq_true (show a.n < 2^w by omega))
  refine ⟨_, load.seq ((exec_word (dst := 2) (Nat.two_pow_pos w)).seq
    (exec_zero (dst := 7))), ⟨Nat.zero_le _, h.zero, rfl, rfl, h.one⟩, h.mem, cap, h.base, ?_⟩
  simp [Data.set, total]

theorem count_next {a : Instance} {w : ℕ} (fit : a.m*3+1+(a.n+1) ≤ 2^w)
    (i : ℕ) (d : D) (h : CountInv a i d) (hi : i < a.n) :
    ∃ t, ExecWithin w countStep d t 4 ∧ CountInv a (i+1) t := by
  let j : Fin a.n := ⟨i,hi⟩
  have val : d.mem (a.m*3+2+i) = .inr (indicator a.side j) := by
    rw [h.mem]
    exact cell ((input a).vertex j)
  have load := exec_loadFieldAt (dst := 8) (tmp := 10) h.base h.idx
    (by omega : a.m*3+2+i < 2^w) val
  refine ⟨_, (load.seq ((exec_add (dst := 7) (a := 7) (b := 8) (x := total a i)
    (y := indicator a.side j) (by exact h.acc) rfl).seq
    (exec_wordAdd (dst := 2) (a := 2) (b := 3) (u := i) (v := 1)
      (by exact h.idx) (by exact h.one) (by omega)))).within,
    ⟨hi, h.zero, h.len, rfl, h.one⟩, h.mem, h.cap, h.base, ?_⟩
  rw [show total a (i+1) = total a i + indicator a.side j by
    simp [total, Finset.sum_range_succ, hi, j]]
  rfl

def tally : Block :=
  .seq Energy.setup <| .seq (.loop test Energy.body) <|
  .seq initCount (.loop test countStep)

theorem tally_spec (a : Instance) {w : ℕ} {s : D} (hs : Energy.entry w (input a) s) :
    ∃ d, ExecWithin w tally s d (17*a.m + 6*a.n + 15) ∧ CountInv a a.n d := by
  have fit := hs.2.1.1
  rw [EnergyInput.size] at fit
  change a.m*3+1+(a.n+1) ≤ 2^w at fit
  obtain ⟨x, setup, hx, _⟩ := Energy.setup_spec w (input a) s hs
  obtain ⟨y, edges, hy, _⟩ := Energy.loop_done w (input a) x hx
  obtain ⟨z, start, hz⟩ := count_start (a := a) fit hy
  obtain ⟨d, vertices, hd⟩ := scan 2 1 (by omega : a.n < 2^w) (CountInv a)
    (fun _ _ h => ⟨h.idx, h.len⟩) hz (count_next fit)
  refine ⟨d, (setup.seq (edges.seq (start.within.seq vertices))).mono ?_, hd⟩
  simp only [input]
  omega

end
end GraphAlgorithms.Cut

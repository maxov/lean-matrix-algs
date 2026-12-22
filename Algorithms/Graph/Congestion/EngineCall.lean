import Algorithms.Graph.Congestion.EngineBorrow

/-! Run sparse extraction as a subroutine. The regional header and
output occupy local scratch while the shared empty forest is restored. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {l : LayoutData V E} {b w p q n : ℕ} {f : E → ℝ} {bals targets : V → ℝ}
    {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
    {mem : ℕ → ℕ ⊕ ℝ}
local notation "B" => pathWidth V
local notation "W" => width V E
local notation "L" => layout (pathWidth V) vertices edges
variable {m : ℕ} (ix : Fin 11 ↪ Fin m) {s : Data real m}

def forestCall (p q k : ℕ) := Exchange.call ix p q k sparseProgram

theorem borrow (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v)
    (price : sparseCost G bals targets f - 1 ≤ n)
    (blank : EmptyForest G L q w s.mem) (zero : s.mem p = .inl 0)
    (data : OutputsSlice s.mem (p+65+(L).scratch) (payload G L B bals targets f))
    (sep : p+65+2^W+2*n ≤ q) (room : q+(L).scratch < 2^w)
    (regs : s.regs (ix 0) = .inl p) (base : s.regs (ix 1) = .inl (p+65))
    (ptr : s.regs (ix 6) = .inl (p+65+2^W)) (one : s.regs (ix 7) = .inl 1)
    (log : s.regs (ix 8) = .inl (p+65+2^W)) (count : s.regs (ix 9) = .inl (L).scratch) :
    ∃ t, ExecWithin w (forestCall ix p q (L).scratch) s t (24*(28*n+2)) ∧
      OutputsSlice t.mem (p+65+((L).output-1)) (result L (G.fastExtract bals targets f).entries) ∧
      (∀ i, i < p ∨ p+65+2^W+2*n ≤ i → t.mem i = s.mem i) ∧
      ∀ i, (∀ j, ix j ≠ i) → t.regs i = s.regs i := by
  have input := blank.input zero data (by omega)
  obtain ⟨u,go,_,out⟩ := sparse_resident vertices edges le hb hr input
  have fit := Extractor.room vertices edges
  have sp := space vertices edges
  have lo := sp.work
  have hi := sp.cuts
  obtain ⟨t,run,ret,reg⟩ := Exchange.invoke ix sep room (by omega)
    regs base ptr one log count blank.valid (go.mono price)
  refine ⟨t,run,?_,fun i hi => ret.keep _ (by omega),reg⟩
  intro i lt
  rw [Nat.add_assoc (p+65)]
  have sz := credit_size bals targets f
  obtain ⟨_,charge,len,_⟩ := fastExtract_spec le hb hr
  have bound := lt
  rw [result,List.length_cons,shipments_length] at bound
  exact (ret.data _ (by omega) (by omega)).trans (out i lt)

end GraphAlgorithms.Congestion.Network.Extractor

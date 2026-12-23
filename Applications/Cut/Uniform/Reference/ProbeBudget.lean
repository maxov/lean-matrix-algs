import Applications.Cut.Uniform.Reference.Tickets
import Applications.Cut.Uniform.Trials.Decoder.Halt

/-! The fair-bit RAM and deterministic decoder produce the probe law
used by the game. Both halt instructions are charged on every turn. -/
noncomputable section
namespace UniformCut.RAM
open Work Grid.Coordinates RAMLib Cslib
open GenericRAM GenericRAM.Algebraic
variable {n m : ℕ}

def probeTime (n m : ℕ) := Decoder.total n m (precision n onlineExponent 5)

theorem probe_budget (m : ℕ) (hn : 2 ≤ n) :
    let r := precision n onlineExponent 5
    Cslib.WordRAM.Fits (ticketWidth n) (0+count n r) ∧
    Cslib.WordRAM.Fits (ticketWidth n) (2^Grid.Coordinates.width r) ∧
    probeTime n m ≤ n * bits n^90 := by
  intro r
  have h := bits_two hn
  obtain ⟨fit,word⟩ := source_fits (precision_ge n onlineExponent 5)
    (show 65*r ≤ ticketWidth n by unfold ticketWidth r precision onlineExponent; omega)
  refine ⟨fit,word,(Decoder.bound (m := m) (show 0 < n by omega)
    ((bits_pos n).trans_le (precision_ge n onlineExponent 5))).trans ?_⟩
  calc
    _ = n * ((100000000000*2469^4)*bits n^4) := by unfold precision onlineExponent; ring
    _ ≤ n * (bits n^86*bits n^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((by decide : 100000000000*2469^4 ≤ 2^86).trans (Nat.pow_le_pow_left h _)))
    _ = _ := by rw [← pow_add]

theorem probe_source (hn : 2 ≤ n) (density : m ≤ n^2) :
    let r := precision n onlineExponent 5
    let B := Grid.Coordinates.width r
    let N := count n r
    let z := Words.run .bit (ticketWidth n) 0 N B
    z.IsQueryBounded (B*N) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    probeTime n m ≤ n * bits n^90 ∧
    (∀ cfg ∈ z.support, ∃ t, cfg = .halted 0 t ∧
      Words.Written 0 N B (Words.start 0 N B) t ∧
      ExecutesSlice (M := real) (ticketWidth n) ((Decoder.program n m r).program 0)
        ⟨0,Words.shared [] t⟩ (Decoder.output r (read m r (layout n r (Words.words 0 N B t))))
        (Decoder.cost n m r + 1)) ∧
    ∀ f, z.expectReal (fun cfg => f (read m r (layout n r (Words.observe 0 N B cfg)))) =
        (probes n m r).mean f := by
  intro r B N z
  obtain ⟨fit,wide,budget⟩ := probe_budget m hn
  obtain ⟨query,bound,halt,law⟩ := source_law m fit wide
  refine ⟨query,bound,budget,?_,law⟩
  intro cfg hc
  obtain ⟨t,eq,written⟩ := halt cfg hc
  have a := bits_two hn
  have fm : m < 2^ticketWidth n := by
    refine density.trans_lt ((Nat.pow_lt_pow_left (Work.width n) (by decide : 2 ≠ 0)).trans_le ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold ticketWidth; omega)
  have room : N < 2^ticketWidth n := by simpa only [WordRAM.Fits,zero_add] using fit
  exact ⟨t,eq,written,Decoder.halt ((bits_pos n).trans_le (precision_ge n onlineExponent 5))
    fm wide room (by unfold ticketWidth; omega) written⟩

end UniformCut.RAM

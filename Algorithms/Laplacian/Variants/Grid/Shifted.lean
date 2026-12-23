import Algorithms.Laplacian.Elimination.Theory.Incidence.Sampler
import Algorithms.Laplacian.Variants.Grid.Bits
import Algorithms.Machine.Randomness.Sampling.Words.Shared

/-! A fair-bit RAM producer for the compact shifted-system stream.
The law concerns the indexed interpretation of the produced buffer.
The cost here ends at the producer's halt. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence.Discrete
open MatrixAlgorithms RAMLib Cslib
variable {n m k w : ℕ}

def sourceTime (n m k : ℕ) :=
  RAMLib.Words.time .bit (count n m (logCopies n k) k) (bits n m (logCopies n k) k)

theorem source_cost (n m k : ℕ) :
    let L := levels (m+n) k
    let r := logCopies n k
    let b := bits n m r k
    let c := count n m r k
    b ≤ 42*L ∧ c ≤ 16401*((m+n+1)*L^3) ∧
    sourceTime n m k ≤ 5000000*((m+n+1)*L^4) := by
  intro L R B C
  have one : 1 ≤ L := levels_pos ..
  have le : levels n k ≤ L := by
    have := Nat.clog_monotone 2 (show n ≤ m+n by omega)
    unfold L levels
    omega
  have word : B ≤ 42*L := by
    have a := Nat.clog_monotone 2 (show m ≤ m+n by omega)
    apply (bits_le n m k).trans
    unfold L levels at *
    omega
  have copies : R ≤ 1024*L^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
  have ext : (m+n)*R+1 ≤ 1024*((m+n+1)*L^2) := by
    have a := Nat.mul_le_mul_left (m+n) copies
    have h : 1 ≤ L^2 := Nat.one_le_pow _ _ one
    rw [mul_left_comm] at a
    rw [add_mul (m+n) 1,one_mul,mul_add]
    omega
  have draws : drawLimit n m R k ≤ 8192*((m+n+1)*L^3) := by
    unfold drawLimit
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ext) le).trans_eq (by ring)
  have size : C ≤ 16401*((m+n+1)*L^3) := by
    have a := (min_le_right ((n+1)*((m+n)*R)) _).trans draws
    have d := Nat.le_mul_of_pos_right (m+n+1) (Nat.one_le_pow 3 L one)
    change n+1+2*min ((n+1)*((m+n)*R)) (drawLimit n m R k) ≤ _
    omega
  refine ⟨word,size,?_⟩
  change (6*B+4+5)*C+3 ≤ _
  have mult := Nat.mul_le_mul (by omega : 6*B+4+5 ≤ 261*L) size
  rw [show 261*L*(16401*((m+n+1)*L^3)) = 4280661*((m+n+1)*L^4) by ring] at mult
  have := Nat.mul_le_mul (show 1 ≤ m+n+1 by omega) (Nat.one_le_pow 4 L one)
  omega

theorem source_fits (wide : 44*levels (m+n) k ≤ w) :
    WordRAM.Fits w (0+count n m (logCopies n k) k) ∧ WordRAM.Fits w (2^bits n m (logCopies n k) k) := by
  let L := levels (m+n) k
  obtain ⟨word,size,_⟩ := source_cost n m k
  have one : 1 ≤ L := levels_pos ..
  constructor
  · rw [WordRAM.Fits,zero_add]
    have vert : m+n+1 ≤ 2^L := by
      have h := Nat.le_pow_clog (by decide : 1 < 2) (m+n)
      have big : 2^(1+Nat.clog 2 (m+n)) ≤ 2^L :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
      rw [pow_add,pow_one] at big
      have := Nat.two_pow_pos (Nat.clog 2 (m+n))
      omega
    apply size.trans_lt
    calc
      _ ≤ 2^15 * (2^L * (2^L)^3) :=
        Nat.mul_le_mul (by decide) (Nat.mul_le_mul vert (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ < _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by unfold L at *; omega)
  exact Nat.pow_lt_pow_right (by decide) (by unfold L at *; omega)

theorem source_law (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (k : ℕ)
    (wide : 44*(levels (m+n) k) ≤ w) :
    let R := logCopies n k
    let B := bits n m R k
    let C := count n m R k
    let z := RAMLib.Words.run .bit w 0 C B
    z.IsQueryBounded (B*C) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    B*C ≤ sourceTime n m k ∧
    (∀ cfg ∈ z.support, ∃ t, cfg = .halted 0 t ∧
      RAMLib.Words.Written 0 C B (RAMLib.Words.start 0 C B) t) ∧
    ∀ f, z.expectReal (fun cfg => f (tickets G d pos (logCopies_pos n k)
        (k := k) (RAMLib.Words.observe 0 C B cfg))) =
      (Sampler.binary.law G d pos k).mean f := by
  intro R B C z
  obtain ⟨fit,word⟩ := source_fits (n := n) (m := m) (k := k) wide
  obtain ⟨calls,allowed,out,_⟩ := RAMLib.Words.supply .bit fit word
  refine ⟨calls,allowed,?_,out,fun f => RAMLib.Words.payoff .bit fit word
    (fun x => f (tickets G d pos (logCopies_pos n k) (k := k) x))⟩

  change B*C ≤ (6*B+4+5)*C+3
  exact (Nat.mul_le_mul_right _ (show B ≤ 6*B+4+5 by omega)).trans (Nat.le_add_right ..)

end GraphAlgorithms.Elim.Incidence.Discrete

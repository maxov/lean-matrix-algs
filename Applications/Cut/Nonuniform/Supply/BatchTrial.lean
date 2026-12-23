import Applications.Cut.Nonuniform.Batch.Work
import Applications.Cut.Nonuniform.Supply.BitSupply

/-! Feed every raw fair-bit outcome into the rational program. Even
when the cut misses its target, the program halts within the bound. -/
namespace SC.Tapes
open Cslib Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
open RAMLib.Tape (observe)
variable {n m k b w : ℕ} {C D G : Fin n → Fin n → ℚ}

def Runs (C : Fin n → Fin n → ℚ) (h : Ready D G)
    (small : ∀ x y, Small (G x y) (2^b)) (m k w : ℕ) (cfg : WordRAM.RandCfg 7)
    (S : Finset (Fin n)) : Prop :=
  ∃ enough : m*tapeLength G ≤ (observe k cfg).length,
    let a : BatchRAM.Input := ⟨GramRAM.symmetric G h.symm b small,m,C,D,observe k cfg,enough⟩
    ∃ t, ExecutesSlice w (BatchRAM.program.program 26) (.initList (.inl 0) (BatchRAM.encoding.encode a))
      (Rational.vector.encode (List.ofFn (Scores.indicator S))) t ∧
      t ≤ BatchRAM.budget a+1 ∧ t ≤ 2000*(BatchRAM.extent n b m k+1)^6

def output (C D G : Fin n → Fin n → ℚ) (m k : ℕ) (cfg : WordRAM.RandCfg 7) :=
  fromBits G C D (arrays m (tapeLength G) k cfg)

def Certified (C : Fin n → Fin n → ℚ) (h : Ready D G)
    (small : ∀ x y, Small (G x y) (2^b)) (m k w : ℕ)
    (P : Finset (Fin n) → Prop) (p : ℝ) : Prop :=
  (source w k).IsQueryBounded k ∧ OracleComp.QueriesSatisfy (· = 1) (source w k) ∧
  (∀ cfg ∈ (source w k).support, ∃ d, cfg = .halted 0 d ∧ RAMLib.Tape.filled (start k) k d ∧
    (∀ i : Fin m, ∀ j : Fin (tapeLength G),
      d.mem (1+(j.val+tapeLength G*i.val)) = (arrays m (tapeLength G) k cfg i j).toNat) ∧
    Runs C h small m k w cfg (output C D G m k cfg)) ∧
  p ≤ ((source w k).eval.toOuterMeasure
    {cfg | Runs C h small m k w cfg (output C D G m k cfg) ∧ P (output C D G m k cfg)}).toReal

theorem certify (h : Ready D G) (small : ∀ x y, Small (G x y) (2^b))
    (le : m*tapeLength G ≤ k) (hw : WordRAM.logWidth 11 (BatchRAM.extent n b m k) ≤ w)
    {P : Finset (Fin n) → Prop} {p : ℝ}
    (success : p ≤ prob (fun u : Fin m → Fin (tapeLength G) → Bool => P (fromBits G C D u))) :
    Certified C h small m k w P p := by
  have fit : WordRAM.Fits w (1+k) := by
    have h8 : WordRAM.logWidth 8 (BatchRAM.extent n b m k) ≤ w :=
      (Nat.mul_le_mul_right _ (by decide : 8 ≤ 11)).trans hw
    have z := (MatrixAlgorithms.space_of_width h8).2
    unfold BatchRAM.extent at z
    change 1+k < 2^w
    omega
  obtain ⟨queries,one,post,law⟩ := supply_arrays le fit
  have actual (cfg) (mem : cfg ∈ (source w k).support) :
      Runs C h small m k w cfg (output C D G m k cfg) := by
    obtain ⟨d,rfl,_⟩ := post cfg mem
    have len : (observe k (.halted 0 d)).length = k := List.length_ofFn
    have enough := le.trans_eq len.symm
    let a : BatchRAM.Input :=
      ⟨GramRAM.symmetric G h.symm b small,m,C,D,observe k (.halted 0 d),enough⟩
    have eq : BatchRAM.size a = BatchRAM.extent n b m k :=
      congrArg (BatchRAM.extent n b m) len
    rw [← eq] at hw
    obtain ⟨t,run,lo,hi⟩ := BatchRAM.run (a := a) ⟨h.symm,h.psd,small⟩ hw
    exact ⟨enough,t,run,lo,eq ▸ hi⟩
  refine ⟨queries,one,?_,success.trans_eq ?_⟩
  · intro cfg mem
    obtain ⟨d,eq,q,cells⟩ := post cfg mem
    exact ⟨d,eq,q,cells,actual cfg mem⟩
  rw [← law,PMF.toOuterMeasure_map_apply]
  congr 1
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext cfg
  rw [ProbComp.support_eval]
  exact ⟨fun ⟨yes,mem⟩ => ⟨⟨actual cfg mem,yes⟩,mem⟩,fun ⟨⟨_,yes⟩,mem⟩ => ⟨yes,mem⟩⟩

theorem trial_success (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y) (hn : 2 ≤ n)
    (h : Ready D G) {B : ℝ} (hb : (gramCost C G : ℝ) ≤ B)
    (small : ∀ x y, Small (G x y) (2^b)) (le : m*tapeLength G ≤ k)
    (hw : WordRAM.logWidth 11 (BatchRAM.extent n b m k) ≤ w) :
    Certified C h small m k w (achieves C D B) (1-(1-1/67108864)^m) :=
  certify h small le hw (tape_success C D G hc hd (by simpa using hn) h hb m)

end SC.Tapes

import Applications.Cut.Nonuniform.Supply.BitArrays

/-! Supply the signs from a halted Frontier WordRAM program. Reading
trial i and sign j requires only the raw Boolean word at its row offset. -/
namespace SC.Tapes
open Cslib Cslib.WordRAM RAMLib.Tape
variable {m n k w : ℕ}

def start (k : ℕ) : Data 7 := ⟨fun _ => 0,fun i => if i = 0 then k else 0⟩

noncomputable def source (w k : ℕ) :=
  runRand w (generate.program 0) (6*k+7) (.running ⟨0,start k⟩)

def arrays (m n k : ℕ) := rows m n ∘ observe k

theorem at_cell {d : Data 7} (post : filled (start k) k d) (le : m*n ≤ k)
    (i : Fin m) (j : Fin n) :
    d.mem (1+(j.val+n*i.val)) = (arrays m n k (.halted 0 d) i j).toNat := by
  have lt := (finProdFinEquiv (i,j)).isLt.trans_le le
  have h := post.2.2.1 ⟨_,lt⟩
  change _ = (rows m n (List.ofFn (bitsAt d.mem 1 k)) i j).toNat
  rw [rows,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact lt),List.getElem_ofFn]
  exact h

theorem supply_arrays (le : m*n ≤ k) (fit : Fits w (1+k)) :
    (source w k).IsQueryBounded k ∧ OracleComp.QueriesSatisfy (· = 1) (source w k) ∧
    (∀ cfg ∈ (source w k).support, ∃ d, cfg = .halted 0 d ∧ filled (start k) k d ∧
      ∀ i : Fin m, ∀ j : Fin n,
        d.mem (1+(j.val+n*i.val)) = (arrays m n k cfg i j).toNat) ∧
    ∀ E : (Fin m → Fin n → Bool) → Prop,
      (((source w k).eval.map (arrays m n k)).toOuterMeasure {a | E a}).toReal = prob E := by
  obtain ⟨count,bits,post,law⟩ := supply (n := k) (x := start k) rfl rfl fit
  refine ⟨count,bits,?_,?_⟩
  · intro cfg hc
    obtain ⟨d,rfl,ok⟩ := post cfg hc
    exact ⟨d,rfl,ok,at_cell ok le⟩
  · intro E
    rw [arrays,← PMF.map_comp,source,law]
    exact distribution le E

end SC.Tapes

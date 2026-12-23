import Algorithms.Laplacian.Resistance.Query
import Algorithms.Laplacian.Resistance.Scores
import Algorithms.Laplacian.Resistance.Random
import Algorithms.Laplacian.Resistance.Theory.Leverage
import Algorithms.Laplacian.Resistance.Peak
import Mathlib.Tactic.FinCases

/-! Oppositely oriented parallel unit edges and a zero-weight self-loop.
One sign row cancels and one reinforces. Averaging the two squared voltage
drops returns the exact resistance. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Checks
open Matrix MatrixAlgorithms RAMLib RAMLib.Approximation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private def pair : Graph 2 3 :=
  ⟨![0,1,1],![1,0,1],![1,1,0],fun i => by fin_cases i <;> norm_num⟩

private theorem connected : pair.PositiveConnected := by
  let R := fun x y => ∃ e, pair.src e = x ∧ pair.dst e = y ∧ 0 < pair.weight e
  have edge : Relation.EqvGen R 0 1 := .rel _ _ ⟨0,rfl,rfl,by norm_num [pair]⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl _
  · exact edge
  · exact .symm _ _ edge
  · exact .refl _

private def signs : Fin 2 → Fin 3 → Bool :=
  ![![true,true,true], ![true,false,true]]

private def solutions : Fin 2 → Vec 2 := ![![0,0], ![1,0]]

private theorem solve (i : Fin 2) : pair.lap *ᵥ solutions i = demand pair (signs i) := by
  rw [lap_apply, demand, signed, transpose_apply, transpose_apply]
  ext j
  fin_cases i <;> fin_cases j <;> norm_num (config := {decide := true})
    [gather, flux, pair, Fin.sum_univ_three, solutions, signs, SC.sg, roots]

example : estimate solutions 0 1 = value connected 0 1 := by
  have eq : pair.lap *ᵥ ![1/2,0] = unit 0 1 := by
    rw [lap_apply, transpose_apply]
    ext i
    fin_cases i <;> norm_num (config := {decide := true})
      [pair, gather, flux, Fin.sum_univ_three, unit, Pi.single_apply]
  rw [value_of_solution connected _ _ eq]
  norm_num [estimate, solutions, Fin.sum_univ_two]

example : SC.proj (feature connected 0 1) (signs 0) = 0 ∧
    SC.proj (feature connected 0 1) (signs 1) = 1 := by
  rw [← projection connected _ _ (solve 0), ← projection connected _ _ (solve 1)]
  norm_num [solutions]

/-- The relative-root block can perform more refinements than the
data words can count. The guard uses a field power throughout. -/
example {s : Data real 10} (x : s.regs 0 = .inr 1)
    (tol : s.regs 1 = .inr (1/65536)) :
    ∃ t, Exec (M := real) 3 Root.relativeCode s t 185 ∧
      t.regs 0 = .inr (Root.relative (1/65536) 1) ∧ t.mem = s.mem := by
  have count : Root.bits (1/65536) 1 = 18 := by
    norm_num [Root.bits,Root.normalized]
    decide
  have run := Root.relative_spec (by norm_num) x tol 3
  rw [Root.relativeCost,count] at run
  exact run

/-- The zero entry takes the checked division path. Only the three output
cells are writable, including on intermediate states. -/
example (s : Data real 24) (input : Root.MapInput 3 0 3 (1/16) s)
    (values : ∀ j : Fin 3, s.mem j.val = .inr (pair.weight j)) :
    ∃ t, ExecWithin (M := real) 8 Root.relativeMap s t 258 ∧
      WritesIn (M := real) 8 Root.relativeMap s (Set.Ico 3 6) ∧
      (∀ j : Fin 3, t.mem j.val = s.mem j.val) ∧ t.mem 5 = .inr 0 ∧
      ∀ j : Fin 3, ∃ a : ℝ, t.mem (3+j.val) = .inr a ∧
        (1-1/16) * pair.weight j ≤ a^2 ∧ a^2 ≤ pair.weight j := by
  have cap (j : Fin 3) : Root.bits (1/16) (pair.weight j) ≤ 6 := by
    refine (Root.bits_le (W := 1) (by norm_num) (pair.nonneg j) ?_).trans ?_
    · fin_cases j <;> norm_num [pair]
    · norm_num
      decide
  obtain ⟨t,run,writes,_,out,keep⟩ := Root.relativeMap_spec (w := 8) input
    (fun j => by simpa using values j) pair.nonneg cap
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨t,run,writes,fun j => keep _ (.inl j.isLt),?_,fun j =>
    ⟨_,out j,Root.relative_lower (by norm_num) (pair.nonneg j),Root.relative_upper _ (pair.nonneg j)⟩⟩
  have zero : Root.relative (1/16) 0 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (Root.relative_upper _ le_rfl) (sq_nonneg _))
  exact (out 2).trans (congrArg Sum.inr zero)

private def scaled (u : ℝ) (hu : 0 < u) : Graph 2 3 :=
  ⟨pair.src,pair.dst,![u,u,0],fun i => by fin_cases i <;> simp [hu.le]⟩

/-- The same width, store bound and instruction budget including the final
halt work at every positive weight scale. -/
example (u : ℝ) (hu : 0 < u) :
    let G := scaled u hu
    let input := Edges.unitEnc.encode (⟨2,3,G⟩,1/2)
    InputFits 32 input ∧ WritesIn (M := real) 32 prepare (initial input) (Set.Iio 18) ∧
    ∃ k, ExecutesSlice (M := real) 32 (prepare.program 0) ⟨0,initial input⟩
      (preparedEnc.encode (prepared G (1/2))) k ∧ k ≤ 370 := by
  have unit : (scaled u hu).unitWeight = u := by
    simp [unitWeight, scaled, List.ofFn_succ, MatrixAlgorithms.Order.unitFactor,
      MatrixAlgorithms.Order.minNonzero, hu.ne']
  have ratio (e : Fin 3) : (scaled u hu).weight e ≤ 1 * (scaled u hu).unitWeight := by
    rw [unit,one_mul]
    fin_cases e <;> simp [scaled,hu.le]
  have bits : prepareBits 1 (1/2) = 6 := by
    norm_num [prepareBits]
    decide
  have run := prepare_run (by norm_num : (0 : ℝ) < 1/2) ratio
    (by decide : Cslib.WordRAM.logWidth 8 (2+3) ≤ 32)
  unfold prepareCost at run
  rw [bits] at run
  exact run

/-- The source draws six bits. Even with cancellation, both demand rows
sum to zero and the whole run takes at most 756 instructions. -/
example :
    (batchClient pair 2 1 (1/2)).Guarantee .word 56 756 6 0
      (fun output => ∃ A, output = Dense.tableEnc.encode ⟨2,2,A⟩ ∧
        ∀ i, ∑ j, A i j = 0) := by
  have unit : pair.unitWeight = 1 := by
    simp [unitWeight, pair, List.ofFn_succ, MatrixAlgorithms.Order.unitFactor,
      MatrixAlgorithms.Order.minNonzero]
  have ratio (e : Fin 3) : pair.weight e ≤ 1 * pair.unitWeight := by
    rw [unit,one_mul]
    fin_cases e <;> simp [pair]
  have bits : prepareBits 1 (1/2) = 6 := by
    norm_num [prepareBits]
    decide
  let ok := fun A : Dense.Mat 2 2 => ∀ i, ∑ j, A i j = 0
  have all (σ : Fin 2 → Fin 3 → Bool) : ok (demands pair (1/2) σ) :=
    fun i => signed_sum pair.inUnits (coefficients pair (1/2)) (σ i)
  have hw : batchWidth 2 3 2 ≤ 56 := by
    rw [batchWidth]
    decide
  have run := batch_guarantee (by norm_num : (0 : ℝ) < 1/2) ratio hw ok
    (δ := 0) (by simp only [Random.miss,all,ite_true,Random.mean_const,le_refl])
  unfold batchCost prepareCost at run
  rw [bits] at run
  exact run

private def potentials : Dense.Mat 2 2 := Matrix.of solutions

example :
    let input := queryInput pair potentials 0 1
    ∃ k, ExecutesSlice (M := real) 32 (queryProgram.program 17) ⟨0,initial input⟩
      (encReal.encode (1/2)) k ∧ k ≤ 50 := by
  have run := (query_run pair potentials 0 1 (by decide : Cslib.WordRAM.logWidth 8 (2+2+2*2) ≤ 32)).2.2
  have answer : estimate potentials 0 1 / pair.unitWeight = 1/2 := by
    norm_num [estimate,potentials,solutions,Fin.sum_univ_two,unitWeight,pair,List.ofFn_succ,
      MatrixAlgorithms.Order.unitFactor, MatrixAlgorithms.Order.minNonzero]
  rw [answer] at run
  exact run

open Request.Tolerances in
/-- Quarter relative error and one percent failure give Y = 4 and K = 512.
The 125 steps include all field arithmetic and the in-place conversion. -/
example :
    ∃ t, Exec (M := real) 10 (setup (le_refl 56) 5)
      (Request.initialState 56 (input pair (1/4) (1/100))) t 125 ∧
      Parameters.Linked Request.Dimensions.bank ⟨2,3,512,4⟩ (by decide : 32 ≤ 56)
        (Request.initialState 32 (Request.request pair 512 4)) t := by
  have ek : exponent ((5:ℕ)/(1/100)) = 9 := by norm_num [exponent]; decide
  have ey : exponent (1/(1/4)) = 2 := by norm_num [exponent]; decide
  have k : Request.Tolerances.round ((5:ℕ)/(1/100)) = 512 := by
    rw [Request.Tolerances.round,ek]
    decide
  have y : Request.Tolerances.round (1/(1/4)) = 4 := by
    rw [Request.Tolerances.round,ey]
    decide
  have run := setup_spec pair (le_refl 56) 5
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/100)
    (by decide : 2 < 2^10) (by decide) (by rw [k]; decide) (by rw [y]; decide)
  simp only [dims,cost,k,y,ek,ey] at run
  exact run

open Request.Tolerances Online in
/-- The width and workspace budget can be fixed before choosing the
weights, even when their ratio is unbounded. The deadline can vary. -/
example :
    ∃ (r : ℕ) (le : 32 ≤ r) (prog : Flat.Program r) (w B : ℕ),
      ∀ (G : Graph 2 3) (h : G.PositiveConnected),
        let d := dims 2 3 5 (1/4) (1/100)
        let xs := input G (1/4) (1/100)
        ∃ T, Request.CheckedOn prog w T xs
          (fun x => Resident.Ready le h d.count w (1/4) x.2) (1/100) ∧
          (∀ two : 2^1 < 2^w, Workspace (Source.coin w two) prog
            (0,Request.initialState r xs) T B) ∧ Request.BitBudget prog w xs d := by
  obtain ⟨i,L,le,prog,k,ok⟩ := peak
  let d := dims 2 3 5 (1/4) (1/100)
  let l := Elim.levels (3+2) d.K
  let base := cost 5 (1/4) (1/100) + 21 + (12+L)*Parameters.time d.size i
  let bound := base + 82000000000 * ((3+2+1)*l^4*d.Y^2*(l+Nat.clog 2 d.Y))
  refine ⟨_,le,prog,Parameters.width d.size k,bound,?_⟩
  intro G h
  obtain ⟨T,checked,_,space,_,bits⟩ := ok G h (1/4) (1/100) (by norm_num) (by norm_num)
  exact ⟨T,checked.mono (fun _ result => result.2) le_rfl,space,bits⟩

/-- A direct call on a resident answer table returns the exact half-ohm
value. It preserves even the scale cell and needs no transient storage. -/
example :
    let xs := answerEnc.encode (answer pair potentials)
    let x := ((initial xs).set 14 (.inl 0)).set 15 (.inl 1)
    let p := Resident.query.program 11
    (∀ fuel, Clock.Space (M := real) 8 p fuel ⟨0,x⟩ 0) ∧
    ∃ j ≤ 44, Executes (M := real) 8 p ⟨0,x⟩ (.inr (1/2)) j := by
  intro xs x p
  have valid : Algebraic.slice 23 answerEnc 8 (answer pair potentials) x := by
    refine ⟨0,rfl,by decide,?_,initial_slice _,?_⟩
    · change 0+(Dense.tableEnc.encode ⟨2,2,potentials⟩ ++ [Sum.inr (α := ℕ) pair.unitWeight]).length ≤ 2^8
      rw [List.length_append,Dense.table_length]
      decide
    intro u hu
    change u ∈ Dense.tableEnc.encode ⟨2,2,potentials⟩ ++ [Sum.inr (α := ℕ) pair.unitWeight] at hu
    rcases List.mem_append.mp hu with h|h
    · exact (Dense.table_fits potentials (by decide : 2 < 2^8) (by decide) (by decide)).2 u h
    obtain rfl := List.mem_singleton.mp h
    rfl
  obtain ⟨t,⟨j,le,go⟩,z,_⟩ := Resident.query_spec (u := 0) (v := 1) valid rfl rfl
  have val : estimate potentials 0 1 / pair.unitWeight = 1/2 := by
    norm_num [estimate,potentials,solutions,Fin.sum_univ_two,unitWeight,pair,List.ofFn_succ,
      MatrixAlgorithms.Order.unitFactor,MatrixAlgorithms.Order.minNonzero]
  have pc (i) (hi : i ≤ Resident.query.size) : real.validPC 8 i = true :=
    decide_eq_true (hi.trans_lt (by decide : Resident.query.size < 2^8))
  have stop := Exec.executes (M := real) go 11 pc (by rw [z]; rfl)
  rw [z,val] at stop
  exact ⟨readOnly.space (by decide : readOnly Resident.query) _ _ 11,j+1,by omega,stop⟩

example :
    let input := scoreInput pair potentials
    ∃ k, ExecutesSlice (M := real) 32 (scoresProgram.program 20) ⟨0,initial input⟩
      (vectorEnc.encode (List.ofFn ![1/2,1/2,0])) k ∧ k ≤ 170 := by
  have run := (scores_run pair potentials
    (by decide : Cslib.WordRAM.logWidth 8 (2+3+2+2*2) ≤ 32)).2.2
  have result : (fun e => pair.weight e * estimate potentials (pair.src e) (pair.dst e)) =
      ![1/2,1/2,0] := by
    funext i
    fin_cases i <;> norm_num [estimate,potentials,solutions,Fin.sum_univ_two,pair]
  rw [result] at run
  exact run

/-- Query the same resident table twice without copying it or drawing any more bits. -/
example {k r w : ℕ} {le : 32 ≤ k} {s : Data real k}
    (src : Resident.Ready le connected r w (1/4) s) :
    ∃ t : Data real k, t.mem = s.mem ∧ Resident.Ready le connected r w (1/4) t := by
  obtain ⟨_,u,_,_,_,_,_,_,first,_,next⟩ := Resident.run src 0 1
  obtain ⟨_,t,_,_,_,_,_,_,second,_,again⟩ := Resident.run next 1 0
  exact ⟨t,second.trans first,again⟩

end GraphAlgorithms.Graph.Resistance.Checks

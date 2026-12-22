import Algorithms.Graph.Congestion.EngineRaw
import Algorithms.Graph.DynamicForest.PathBottleneck
import Algorithms.Graph.DynamicForest.PathQueries
import Algorithms.Graph.DynamicForest.PathInput
import Mathlib.Tactic.FinCases
import Algorithms.Graph.Congestion.Theory.PathIndex
import Algorithms.Graph.Congestion.Theory.FastExtract

/-! A simple path with the last edge oriented backwards. The signed
forest query must still send the full unit to the last vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.ForestClient
open Network Finset

private def path : Network (Fin 3) Bool where
  src i := if i then 0 else 2
  dst _ := 1
  cap _ := 1
  nonneg _ := zero_le_one

private def flow (i : Bool) : ℝ := if i then 1 else -1
private def b (v : Fin 3) : ℝ := if v = 0 then 1 else 0
private def r (v : Fin 3) : ℝ := if v = 2 then 1 else 0

-- The middle vertex has no outgoing records. Skipping its row keeps
-- both signed edges in the same order as the full scan.
example :
    let A : Finset (Fin 3) := {0,2}
    (path.flowStack flow).reverse =
      path.sourceScan (Fintype.equivFin Bool).symm (vertexOrder A) := by
  intro A
  rw [flowStack_local (A := A) _ _ (by intro e _; cases e <;> simp [path,A])]
  apply List.filter_eq_self.mpr
  intro e _
  cases e <;> norm_num [flow]

example : (balanceStack b).reverse =
    (vertexOrder ({0,2} : Finset (Fin 3))).filter (fun v => decide (b v ≠ 0)) := by
  apply balanceStack_local
  intro v hv
  by_cases h : v = 0
  · simp [h]
  simp [b,h] at hv

private theorem le (v : Fin 3) : b v - r v ≤ path.net flow v := by
  fin_cases v <;> norm_num [b,r,flow,path,net,column]

private theorem hb (v) : 0 ≤ b v := by unfold b; split <;> norm_num
private theorem hr (v) : 0 ≤ r v := by unfold r; split <;> norm_num

example : (path.extract b r flow).1 0 2 = 1 := by
  obtain ⟨pos,row,col,_⟩ := (extract_spec le hb hr).1.spec hr
  have a := row 0
  rw [sum_eq_single 2] at a
  · exact a
  · intro v _ ne
    have z := (single_le_sum (fun u _ => pos u v) (mem_univ 0)).trans (col v)
    rw [r,ite_eq_right ne] at z
    exact le_antisymm z (pos 0 v)
  simp

private theorem path_bound : path.pathEdits b r flow ≤ 168 := by
  apply (extract_edits (w := 2) (by simp) le hb hr).trans
  have bound := (extract_spec le hb hr).2
  have a : live b = {0} := by ext; simp [b]
  have c : live r = {2} := by ext; simp [r]
  have f : live flow = univ := by ext i; cases i <;> norm_num [flow]
  simp [credit,pending,a,c,f] at bound
  omega

example : DynamicForest.Answers (path.successor flow ∅) (path.extractEvents b r flow)
    (path.indexedQueries 2 b r flow).1 ∧ (path.indexedQueries 2 b r flow).2 ≤ 168 := by
  have ans := indexed_queries (w := 2) (by simp) le hb hr
  refine ⟨ans.1,ans.2.1.trans ?_⟩
  exact path_bound


open DynamicForest

private def parent : Fin 3 → Option (Fin 3) := ![some 1,some 2,none]
private def full : Index (Fin 3) := { Index.init (fun _ => 0) with up := parent }

private theorem oriented : path.Forest flow univ := by
  refine ⟨fun i _ => ?_,?_,fun v => 2-v.val,?_⟩
  · cases i <;> norm_num [flow]
  · intro i _ j _; cases i <;> cases j <;> norm_num [path,flow,tailAt]
  intro i _; cases i <;> norm_num [path,flow,tailAt,headAt]

private theorem valid : full.Valid (path.successor flow univ) (fun _ _ => False)
    (fun _ => 0) := by
  refine ⟨?_,(Index.initial _).paths,⟨by simp,by simp⟩⟩
  intro x y
  change parent x = some y ↔ _
  fin_cases x <;> fin_cases y <;> norm_num [parent,successor,flow,path,tailAt,headAt,
    Bool.exists_bool]

/-- Both edges are exhausted at once. Cleanup must find the second
edge even if the first cut disconnects it from vertex zero. -/
example :
    let z := clean 2 3 7 full [0]
    z.removed.Nodup ∧ z.removed.length = 2 ∧ z.queries = 5 := by
  have pay (i) : |flow i - flow i| + |flow i| = |flow i| := by simp
  have weights : path.ResidualWeights flow flow univ (fun _ => 0) := by
    intro i _; simp
  have reach (i) (_ : i ∈ (univ : Finset Bool)) (_ : flow i ≠ 0) :
      path.follows flow univ 0 (path.tailAt flow i) := by
    cases i
    · have e : path.successor flow univ 0 1 := by
        exact ⟨true,mem_univ _,by norm_num [path,flow,tailAt],by norm_num [path,flow,headAt]⟩
      rw [show path.tailAt flow false = 1 by norm_num [path,flow,tailAt]]
      exact .single e
    rw [show path.tailAt flow true = 0 by norm_num [path,flow,tailAt]]
  obtain ⟨nd,_,len,q,_⟩ := weights.clean oriented pay reach valid (b := 2) (by simp)
  have sz : cuts univ (flow-flow) = 2 := by simp [cuts,live]
  rw [sz] at len q
  exact ⟨nd,len,q⟩


private theorem fast_path : (path.fastExtract b r flow).matrix 0 2 = 1 ∧
    (path.fastExtract b r flow).splices ≤ 224 := by
  obtain ⟨run,count,_⟩ := fastExtract_spec le hb hr
  obtain ⟨pos,row,col,_⟩ := run.spec hr
  constructor
  · have a := row 0
    rw [sum_eq_single 2] at a
    · exact a
    · intro v _ ne
      have z := (single_le_sum (fun u _ => pos u v) (mem_univ 0)).trans (col v)
      rw [r,ite_eq_right ne] at z
      exact le_antisymm z (pos 0 v)
    simp
  apply (fast_splices (w := 2) (by simp) le hb hr).trans
  have a : live b = {0} := by ext; simp [b]
  have c : live r = {2} := by ext; simp [r]
  have f : live flow = univ := by ext i; cases i <;> norm_num [flow]
  simp [credit,pending,a,c,f] at count
  omega

/-- The controller chooses the links and shipments from the signed input. -/
example :
    let l := Extractor.layout (pathWidth (Fin 3)) (Fintype.equivFin (Fin 3)).toEmbedding
      (Fintype.equivFin Bool).toEmbedding
    ∃ xs j, shipments xs 0 2 = 1 ∧
      Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real) 24
        (Extractor.sparseProgram.program 64) (Extractor.sparseEntry path l (pathWidth (Fin 3)) b r flow)
        (Extractor.result l xs) j ∧ j ≤ 54+61664*5*3^3 := by
  obtain ⟨_,_,j,run,cost⟩ := Extractor.sparse_program
    (Fintype.equivFin _).toEmbedding (Fintype.equivFin _).toEmbedding le hb hr
  exact ⟨(path.fastExtract b r flow).entries,j,fast_path.1,run,cost⟩

/-- All three sparse inputs can be empty. The program must still return a zero count. -/
example :
    let l := Extractor.layout (pathWidth (Fin 3)) (Fintype.equivFin (Fin 3)).toEmbedding
      (Fintype.equivFin Bool).toEmbedding
    ∃ j, Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real) 24
      (Extractor.sparseProgram.program 64) (Extractor.sparseEntry path l (pathWidth (Fin 3)) 0 0 0)
      [.inl 0] j := by
  have ok : ∀ v, (0 : Fin 3 → ℝ) v - (0 : Fin 3 → ℝ) v ≤ path.net 0 v := by simp [net]
  obtain ⟨_,len,j,run,_⟩ := Extractor.sparse_program (Fintype.equivFin _).toEmbedding
    (Fintype.equivFin _).toEmbedding ok (fun _ => le_rfl) (fun _ => le_rfl)
  have empty : (path.fastExtract 0 0 0).entries = [] := by
    apply List.eq_nil_of_length_eq_zero
    exact Nat.eq_zero_of_le_zero (len.trans (by simp [pending,live]))
  rw [empty] at run
  exact ⟨j,run⟩

-- From the encoded singleton paths the assembled program must follow
-- both links and return the address of vertex two.
example :
    let a := RAMLib.Algebraic.PathNode.arena 2 (Function.Embedding.refl (Fin 3))
    let entry := RAMLib.Algebraic.PathStore.input a 2 (fun _ => 0) parent (some 0)
    ∃ j, Cslib.GenericRAM.Executes (M := Cslib.GenericRAM.Algebraic.real) 14 (Machine.accessPath.program 16)
      ⟨0,entry⟩ (.inl 41) j ∧ j ≤ Machine.cost 2 4+1 := by
  obtain ⟨⟨y,j,halt,le,_,root⟩,_⟩ :=
    Machine.root_from_input (b := 2) (w := 14) oriented.rooted valid.parent
      (Function.Embedding.refl (Fin 3)) (by decide) (by decide) (by decide) (fun _ => 0) 0
  have eq : y = 2 := by
    fin_cases y
    · exact (root 1 ((valid.parent 0 1).mp rfl)).elim
    · exact (root 2 ((valid.parent 1 2).mp rfl)).elim
    rfl
  subst y
  exact ⟨j,halt,le⟩

example :
    let es := path.extractEvents b r flow
    let a := RAMLib.Algebraic.PathNode.arena 3 (Function.Embedding.refl (Fin 3))
    ∃ ys j, Answers (path.successor flow ∅) es ys ∧
      Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real) 20
        (Machine.replay.program 43) (Machine.entry a 3 (fun _ => 0) (fun _ => none) es)
        (Machine.replies a ys) j ∧ j ≤ pathCost 3 5 := by
  obtain ⟨ok,j,run,bd⟩ := path_program (Function.Embedding.refl _) le hb hr
  exact ⟨_,j,ok,run,bd⟩


open Machine

/-- Two ties in the same path. The source, budget, weights and links are the
only data inputs. The machine discovers both cuts and returns one unit. -/
example :
    let a := RAMLib.Algebraic.PathNode.arena 2 (Function.Embedding.refl (Fin 3))
    ∃ xs : List (Fin 3), xs.Nodup ∧ xs.toFinset = {0,1} ∧
      ∃ j, Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real) 20
        (reducePath.program 43) (cutEntry a 2 (fun _ => 1) parent 0 2)
        (.inr 1 :: xs.map (leaf a)) j := by
  let P := path.successor flow univ
  let f : Fin 3 → ℝ := fun _ => 1
  have pos : ∀ ⦃u v⦄, P u v → 0 < f u := fun _ _ _ => zero_lt_one
  obtain ⟨m,xs,j,best,nd,mem,run,_⟩ := bottleneck_program (b := 2) oriented.rooted
    valid.parent pos (Function.Embedding.refl _) (by decide) 0 2
  have e₀ : P 0 1 := (valid.parent _ _).mp rfl
  have e₁ : P 1 2 := (valid.parent _ _).mp rfl
  have h₀ : OnPath P 0 0 := ⟨.refl,fun rt => rt 1 e₀⟩
  have h₁ : OnPath P 0 1 := ⟨.single e₀,fun rt => rt 2 e₁⟩
  have amount : RAMLib.Sequence.capBy 2 m = 1 := by
    cases m with
    | none => exact (best 0 h₀).elim
    | some z =>
      have val : z.2 = 1 := best.2.1.symm
      change min (2 : ℝ) z.2 = 1
      rw [val]; norm_num
  rw [amount] at mem run
  refine ⟨xs,nd,?_,j,run⟩
  have rt : IsRoot P 2 := fun y edge => by cases (valid.parent _ _).mpr edge
  ext x
  rw [List.mem_toFinset,mem]
  fin_cases x
  · exact iff_of_true ⟨h₀,rfl⟩ (by simp)
  · exact iff_of_true ⟨h₁,rfl⟩ (by simp)
  exact iff_of_false (fun hit => hit.1.2 rt) (by simp)

end GraphAlgorithms.Congestion.ForestClient

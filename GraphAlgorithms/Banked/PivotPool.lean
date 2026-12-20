import GraphAlgorithms.Banked.PivotRank

/-! Uniform pivot removal. Copy the last live label into the chosen
slot and shrink the pool. Stale storage beyond the new end is ignored. -/
namespace GraphAlgorithms.Elim.Pool
open RealRAM
noncomputable section
open Finset MeasureTheory
variable {n m : ℕ} {V : Finset (Fin n)} {s : Memory}

def pop : Extended 0 :=
  .storeNat 18 (.lit 0) (.load 19 low) ;;
  .storeNat 19 low (.load 19 (.sub count (.lit 1))) ;;
  .storeNat 20 (.lit 0) (.sub count (.lit 1))
def program := rank ;; pop

structure Stored (V : Finset (Fin n)) (v : Fin m → Fin n) (s : Memory) : Prop where
  size : s.nat 20 0 = m
  labels : ∀ i : Fin m, s.nat 19 i = (v i).val
  inj : Function.Injective v
  mem : ∀ k, k ∈ V ↔ ∃ i, v i = k

variable (v : Fin (m+1) → Fin n) (j : Fin (m+1))

def remove (i : Fin m) : Fin (m+1) := if i.castSucc = j then Fin.last m else i.castSucc

theorem remove_inj : Function.Injective (remove j) := by
  intro a b eq
  unfold remove at eq
  split_ifs at eq <;> simp only [Fin.ext_iff,Fin.val_last,Fin.val_castSucc] at * <;> omega

theorem remove_ne (i : Fin m) : remove j i ≠ j := by
  unfold remove
  split
  · subst j; exact Ne.symm (Fin.castSucc_ne_last i)
  assumption

theorem remove_range (i : Fin (m+1)) (ne : i ≠ j) : ∃ l, remove j l = i := by
  by_cases lt : i.val < m
  · exact ⟨⟨i,lt⟩,ite_eq_right ne⟩
  have last : i = Fin.last m := Fin.ext (by simp; omega)
  have hj : j.val < m := by omega
  exact ⟨⟨j,hj⟩,(ite_eq_left (show (⟨j,hj⟩ : Fin m).castSucc = j from rfl)).trans last.symm⟩

theorem pop_spec (h : Stored V v s) (r : s.nat 12 0 = j.val) :
    let a := RealRAM.run pop emptyEnv s
    a.value.nat 18 0 = (v j).val ∧ Stored (V.erase (v j)) (v ∘ remove j) a.value ∧
      a.usage.steps ≤ 19 ∧ a.usage.peakNat ≤ max n (peak (m+1)) := by
  have tail : s.nat 19 m = (v (Fin.last m)).val := h.labels (Fin.last m)
  let t := ((s.writeNat 18 0 (v j).val).writeNat 19 j (v (Fin.last m)).val).writeNat 20 0 m
  have val : (RealRAM.run pop emptyEnv s).value = t := by
    simp [t,pop,Code.run,NatExpr.eval,NatExpr.read,low,count,Memory.writeNat,
      r,h.size,h.labels j,tail]
  dsimp only
  rw [val]
  refine ⟨rfl,⟨rfl,?_,h.inj.comp (remove_inj j),?_⟩,?_,?_⟩
  · intro i
    have a : s.nat 19 i = (v i.castSucc).val := h.labels i.castSucc
    simp [t,Memory.writeNat,Function.update_apply,remove,a,Fin.ext_iff]
    split <;> rfl
  · intro k
    rw [mem_erase,h.mem]
    constructor
    · rintro ⟨ne,i,rfl⟩
      obtain ⟨l,e⟩ := remove_range j i (fun eq => ne (congrArg v eq))
      exact ⟨l,congrArg v e⟩
    rintro ⟨l,rfl⟩
    exact ⟨fun e => remove_ne j l (h.inj e),_,rfl⟩
  · exact le_rfl
  · have a := (v j).isLt
    have b := (v (Fin.last m)).isLt
    simp [pop,Code.run,NatExpr.eval,NatExpr.peak,NatExpr.read,Usage.append,Memory.writeNat,
      low,count,h.size,r,h.labels j,tail,peak]
    omega

def slot (u : ℝ) (hu : u ∈ Set.Ico 0 1) : Fin (m+1) :=
  ⟨index (m+1) u,index_lt (Nat.succ_pos _) hu⟩

theorem measured (u : ℝ) (hu : u ∈ Set.Ico 0 1) (h : Stored V v s) (ticket : s.scalar 18 0 = u) :
    let a := RealRAM.run program emptyEnv s
    let i := slot (m := m) u hu
    Frame program.writes s a.value ∧ a.value.nat 18 0 = (v i).val ∧
      Stored (V.erase (v i)) (v ∘ remove i) a.value ∧
      a.usage.steps ≤ 37 + 37 * Nat.clog 2 (m+1) ∧
      a.usage.peakNat ≤ max n (peak (m+1)) := by
  let r := RealRAM.run rank emptyEnv s
  have f := rank.frame emptyEnv s
  have hold : Stored V v r.value :=
    ⟨(congrFun (f.nat 20 (by simp [rank,loop,half,Code.writes,Region.union])) _).trans h.size,
      fun i => (congrFun (f.nat 19 (by simp [rank,loop,half,Code.writes,Region.union])) _).trans
        (h.labels i),h.inj,h.mem⟩
  obtain ⟨pick,tm,pk⟩ := rank_spec h.size ticket (Nat.succ_pos m) hu
  obtain ⟨out,rest,cost,bound⟩ := pop_spec v (slot u hu) hold pick
  exact ⟨program.frame _ _,out,rest,(Nat.add_le_add tm cost).trans (by omega),
    max_le (pk.trans (le_max_right _ _)) bound⟩

/-- Each live label is returned with probability exactly 1 / pool size,
for any encoding of this pool with the indicated tape value. -/
theorem law (init : ℝ → Memory) (ok : ∀ u, u ∈ Set.Ico (0:ℝ) 1 →
    Stored V v (init u) ∧ (init u).scalar 18 0 = u) (k : Fin n) (hk : k ∈ V) :
    (volume {u : ℝ | u ∈ Set.Ico 0 1 ∧
      (RealRAM.run program emptyEnv (init u)).value.nat 18 0 = k.val}).toReal =
      1 / (V.card:ℝ) := by
  have base := (ok 0 ⟨le_rfl,zero_lt_one⟩).1
  obtain ⟨i,rfl⟩ := (base.mem k).mp hk
  have count : V.card = m+1 := by
    have eq : V = univ.image v := by ext x; simp [base.mem]
    rw [eq,card_image_of_injective _ base.inj,card_univ,Fintype.card_fin]
  rw [count]
  convert uniform i using 3
  ext u
  simp only [Set.mem_ofPred]
  by_cases hu : u ∈ Set.Ico (0:ℝ) 1
  · rw [(measured v u hu (ok u hu).1 (ok u hu).2).2.1,Fin.val_inj,base.inj.eq_iff]
    exact and_congr_right fun _ => Fin.ext_iff
  simp [hu]

end
end GraphAlgorithms.Elim.Pool

import GraphAlgorithms.Banked.IncidenceScan

/-! From the chosen vertex and two fresh tape blocks to the updated rows.
The degree and the search depth are produced by the commands themselves. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n : ℕ} {s : Memory} {D : Finset (Fin n)} {H L : Bag n} {k : Fin n}

def power {d : ℕ} : NatExpr d true := .load 8 (.lit 2)
def double : Extended 1 :=
  .storeNat 8 (.lit 1) (.add Quantile.bits (.lit 1)) ;;
  .storeNat 8 (.lit 2) (.mul power (.lit 2))
def tick : Extended 1 := .branch (.lt power Quantile.count) double .skip
def depth : Extended 0 :=
  .storeNat 8 (.lit 1) (.lit 0) ;; .storeNat 8 (.lit 2) (.lit 1) ;;
  .forRange Quantile.count tick

theorem depth_spec (h : Buffer k L s) :
    let r := RealRAM.run depth emptyEnv s
    Buffer k L r.value ∧ r.value.nat 8 1 = Nat.clog 2 L.length ∧
      r.usage.steps ≤ 9 + L.length * 20 := by
  let d := L.length
  let b := Nat.clog 2 d
  let I (i : ℕ) (t : Memory) := Buffer k L t ∧ t.nat 8 1 = min i b ∧ t.nat 8 2 = 2^(min i b)
  let a := (s.writeNat 8 1 0).writeNat 8 2 1
  have start : I 0 a :=
    ⟨⟨h.len,fun j hj => h.cells j hj⟩,by simp [a,Memory.writeNat],by simp [a,Memory.writeNat]⟩
  have loop : Hoare (Code.forRange Quantile.count tick) (I 0) (I d) (3 + d*20) := by
    apply Hoare.loop_const _ d I 18
    · exact fun _ hz => ⟨hz.1.len,hz⟩
    intro i _ t ht
    have test : (Test.lt power Quantile.count).read (push i emptyEnv) t = decide (i < b) := by
      change decide (t.nat 8 2 < t.nat 8 0) = _
      rw [ht.2.2,ht.1.len,decide_eq_decide,← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      simp [b,d]
    simp only [tick,Code.run,Test.eval,test,Usage.append]
    by_cases lt : i < b
    · rw [ite_eq_left (decide_eq_true lt)]
      refine ⟨⟨⟨ht.1.len,fun j hj => ht.1.cells j hj⟩,?_,?_⟩,le_rfl⟩
      · change t.nat 8 1 + 1 = _
        rw [ht.2.1]; omega
      · change t.nat 8 2 * 2 = _
        rw [ht.2.2,min_eq_left lt.le,min_eq_left lt,pow_succ]
    rw [ite_eq_right (by simpa using lt : ¬decide (i < b) = true)]
    exact ⟨by simpa [I,min_eq_right (by omega : b ≤ i+1),min_eq_right (by omega : b ≤ i)]
      using ht,show 6 ≤ 18 by decide⟩
  obtain ⟨⟨buf,eq,_⟩,tm⟩ := loop a start
  have le : b ≤ d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self.le)
  rw [min_eq_right le] at eq
  exact ⟨buf,eq,(Nat.add_le_add_left (Nat.add_le_add_left tm 3) 3).trans (by unfold d; omega)⟩

def collect := readRow ;; depth
def mark : Extended 0 := .storeNat 23 pivot (.lit 1)
def commit := scatter ;; mark
def advance := collect ;; RAM.program ;; commit

def work (old d : ℕ) := 23 + 42*old + 92*d + batchCost d

theorem collected (fresh : k ∉ D) (h : Ready D H k s) :
    let r := RealRAM.run collect emptyEnv s
    Ready D H k r.value ∧ Buffer k (star (live D H) k) r.value ∧
    r.value.nat 8 1 = Nat.clog 2 (degree (live D H) k) ∧
    r.usage.steps ≤ 16 + degree H k * 42 + degree (live D H) k * 20 := by
  obtain ⟨buf,c⟩ := read_spec fresh s h
  obtain ⟨out,bits,t⟩ := depth_spec buf
  have f := collect.frame emptyEnv s
  refine ⟨⟨h.rows.frame f ?_ ?_ ?_ ?_,h.flags.frame f ?_,
    (congrFun (f.nat 18 ?_) 0).trans h.chosen⟩,out,bits,
    (Nat.add_le_add c t).trans (by unfold degree; omega)⟩
  all_goals simp [collect,readRow,visit,accept,depth,tick,double,Code.writes,Region.union,scalarBank]

theorem collect_spec (fresh : k ∉ D) (h : Ready D H k s)
    {u v : Vec (degree (live D H) k)}
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1)
    (x : Holds 10 u s) (y : Holds 11 v s) :
    let r := RealRAM.run collect emptyEnv s
    Ready D H k r.value ∧
    (RAM.Source n).holds (request (live D H) k u v hu hv) r.value ∧
    r.usage.steps ≤ 16 + degree H k * 42 + degree (live D H) k * 20 := by
  obtain ⟨keep,out,bits,tm⟩ := collected fresh h
  have f := collect.frame emptyEnv s
  refine ⟨keep,⟨⟨out.len,bits,fun i => (out.cells i i.isLt).2,?_,?_⟩,
    fun i => (out.cells i i.isLt).1⟩,?_⟩
  · exact fun i => (congrFun (f.scalar 10 (by
      simp [collect,readRow,visit,accept,depth,tick,double,Code.writes,Region.union,scalarBank])) i).trans (x i)
  · exact fun i => (congrFun (f.scalar 11 (by
      simp [collect,readRow,visit,accept,depth,tick,double,Code.writes,Region.union,scalarBank])) i).trans (y i)
  exact tm

theorem commit_spec (h : Ready D H k s) (B : RAM.Block n) (r : (RAM.Target n).holds B s) :
    let t := RealRAM.run commit emptyEnv s
    Rows (H ++ List.ofFn B.data) t.value ∧ Marked (insert k D) t.value ∧
    t.usage.steps ≤ 7 + B.n * 72 := by
  obtain ⟨rows,tm⟩ := scatter_spec B s ⟨h.rows,r⟩
  let z := (RealRAM.run scatter emptyEnv s).value
  have f := scatter.frame emptyEnv s
  have flags : Marked D z := h.flags.frame f (by
    simp [scatter,addEdge,appendOne,Code.writes,Region.union,scalarBank])
  have pos : z.nat 18 0 = k.val := (congrFun (f.nat 18 (by
    simp [scatter,addEdge,appendOne,Code.writes,Region.union,scalarBank])) _).trans h.chosen
  refine ⟨rows.frame (mark.frame emptyEnv z) ?_ ?_ ?_ ?_,?_,
    (Nat.add_le_add_right tm 4).trans (by omega)⟩
  all_goals try simp [mark,Code.writes]
  intro i
  change (z.writeNat 23 (z.nat 18 0) 1).nat 23 i = _
  simp [Memory.writeNat,Function.update_apply,pos,flags i,Fin.ext_iff]
  split_ifs <;> grind

private theorem after_batch (h : Ready D H k s) :
    Ready D H k (RealRAM.run RAM.program emptyEnv s).value := by
  have f := RAM.program.frame emptyEnv s
  refine ⟨h.rows.frame f ?_ ?_ ?_ ?_,h.flags.frame f ?_,(congrFun (f.nat 18 ?_) 0).trans h.chosen⟩
  all_goals simp [RAM.program,Quantile.program,Quantile.phase,Quantile.scan,Quantile.scanBody,
    Quantile.body,Quantile.search,Quantile.bisect,Quantile.bank,RAM.emit,RAM.writeEdge,
    Code.writes,Region.union,scalarBank]

theorem finish_batch (a : RAM.Star n) (h : Ready D H k s) (src : (RAM.Source n).holds a s) :
    let r := RealRAM.run (RAM.program ;; commit) emptyEnv s
    Rows (H ++ List.ofFn (RAM.result a).data) r.value ∧ Marked (insert k D) r.value ∧
    r.usage.steps ≤ batchCost a.input.n + (7+a.input.n*72) := by
  obtain ⟨out,tm,_⟩ := RAM.measured_batch a s src
  obtain ⟨newRows,flags,price⟩ := commit_spec (after_batch h) (RAM.result a) out
  exact ⟨newRows,flags,Nat.add_le_add tm price⟩

theorem advance_spec (fresh : k ∉ D) {u v : Vec (degree (live D H) k)}
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1) :
    let t := (request (live D H) k u v hu hv).input.pairs
    Hoare advance (fun s => Ready D H k s ∧ Holds 10 u s ∧ Holds 11 v s)
      (fun s => Rows (H ++ batch (live D H) k t) s ∧ Marked (insert k D) s)
      (work (degree H k) (degree (live D H) k)) := by
  let a := request (live D H) k u v hu hv
  let middle := fun s => Ready D H k s ∧ (RAM.Source n).holds a s
  have read : Hoare collect (fun s => Ready D H k s ∧ Holds 10 u s ∧ Holds 11 v s)
      middle (16 + degree H k * 42 + degree (live D H) k * 20) := by
    rintro s ⟨h,x,y⟩
    obtain ⟨r,b,c⟩ := collect_spec fresh h hu hv x y
    exact ⟨⟨r,b⟩,c⟩
  have write : Hoare (RAM.program ;; commit) middle
      (fun s => Rows (H ++ List.ofFn (RAM.result a).data) s ∧ Marked (insert k D) s)
      (batchCost a.input.n + (7+a.input.n*72)) := by
    rintro s ⟨h,p⟩
    obtain ⟨rows,flags,c⟩ := finish_batch a h p
    exact ⟨⟨rows,flags⟩,c⟩
  have eq : List.ofFn (RAM.result a).data = batch (live D H) k a.input.pairs := rfl
  rw [eq] at write
  apply (read.seq write).mono
  change 16 + _ + _ + (batchCost (degree (live D H) k) + (7 + degree (live D H) k * 72)) ≤ _
  unfold work
  omega

end
end GraphAlgorithms.Elim.Incidence

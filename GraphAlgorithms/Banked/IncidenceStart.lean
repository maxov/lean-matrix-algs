import GraphAlgorithms.Banked.SparseSolve
import GraphAlgorithms.Banked.IncidenceGround

/-! Set up the live pivot pool and empty output in the same memory
as the original shifted system. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset MatrixAlgorithms.SparseFactor
variable {n m r M : ℕ} {G : Graph n m} {d b : Vec n} {s t : Memory}
  {w : Supply (n+1) M}

def label : Extended 0 := .forRange Pool.count (.storeNat 19 idx (.add idx (.lit 1)))
def seed : Extended 0 :=
  .storeNat 20 (.lit 0) (header 0) ;;
  .storeNat 0 (.lit 0) (.add (header 0) (.lit 1)) ;;
  .storeNat 0 (.lit 3) (.lit 0) ;; label

def init := seed ;; clear ;; populate
def initTime (n m r : ℕ) := 16+n*7 + (3+(n+1)*8 + (8+(m+n)*(37+r*72)))

theorem label_spec (h : s.nat 20 0 = n) :
    let a := RealRAM.run label emptyEnv s
    Pool.Stored (Elim.active n) Fin.succ a.value ∧ a.usage.steps ≤ 3+n*7 := by
  let I (i : ℕ) (t : Memory) := t.nat 20 0 = n ∧ ∀ j < i, t.nat 19 j = j+1
  have loop : Hoare label (· = s) (I n) (3+n*7) := by
    apply Hoare.loop_const _ n I 5
    · rintro _ rfl; exact ⟨h,h,by simp⟩
    intro i _ t ht
    refine ⟨⟨ht.1,fun j hj => ?_⟩,le_rfl⟩
    change (t.writeNat 19 i (i+1)).nat 19 j = _
    by_cases eq : j = i
    · simp [Memory.writeNat,eq]
    simpa [Memory.writeNat,eq] using ht.2 j (by omega)
  obtain ⟨⟨len,labels⟩,tm⟩ := loop s rfl
  exact ⟨⟨len,fun i => labels i i.isLt,Fin.succ_injective _,fun k => by simp [Elim.active]⟩,tm⟩

theorem seed_spec (inp : Input G d b s) (cnt : s.nat 0 4 = r) :
    let a := RealRAM.run seed emptyEnv s
    Pool.Stored (Elim.active n) Fin.succ a.value ∧ Data G d r a.value ∧
    a.value.nat 0 3 = 0 ∧ a.value.nat 0 2 = s.nat 0 2 ∧ a.usage.steps ≤ 16+n*7 := by
  let u := ((s.writeNat 20 0 (s.nat 0 0)).writeNat 0 0 (s.nat 0 0+1)).writeNat 0 3 0
  have count : u.nat 20 0 = n := inp.graph.vertices
  obtain ⟨pool,tm⟩ := label_spec count
  have f := label.frame emptyEnv u
  have hn (j : ℕ) (hj : j ≤ 2) := f.nat j (by simp [label,Code.writes]; omega)
  have hs (j : ℕ) := f.scalar j (by simp [label,Code.writes])
  have dim : u.nat 0 0 = n+1 := congrArg (· + 1) inp.graph.vertices
  have keep := hn 0 (by decide)
  refine ⟨pool,⟨(congrFun keep _).trans dim,(congrFun keep _).trans inp.graph.edges,
    (congrFun keep _).trans cnt,fun i => (congrFun (hn 1 (by decide)) _).trans (inp.graph.src i),
    fun i => (congrFun (hn 2 (by decide)) _).trans (inp.graph.dst i),
    fun i => (congrFun (hs 0) _).trans (inp.graph.weight i),
    fun i => (congrFun (hs 4) _).trans (inp.diag i)⟩,congrFun keep 3,congrFun keep 2,?_⟩
  exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left tm 3) 6) 4).trans (by omega)

local macro "initBanks" : tactic => `(tactic|
  simp [init,seed,label,clear,populate,insertEdge,stage,placeCopies,repeatEdge,
    addEdge,appendOne,Code.writes,Region.union,scalarBank])

theorem init_spec (pos : ∀ i, 0 < d i) (hr : 0 < r) (inp : Input G d b s)
    (cnt : s.nat 0 4 = r) (sup : Loaded w s) :
    let z := RealRAM.run init emptyEnv s
    let a := Elim.setup G d pos r hr
    State w (Elim.active n) Fin.succ a ∅ a.edges z.value ∧
    z.value.nat 0 1 = m ∧ z.value.nat 0 2 = s.nat 0 2 ∧ z.usage.steps ≤ initTime n m r := by
  obtain ⟨pool,data,empty,prec,c₁⟩ := seed_spec inp cnt
  let t := (RealRAM.run seed emptyEnv s).value
  obtain ⟨⟨rows,flags⟩,c₂⟩ := clear_spec (n+1) t data.dim
  let u := (RealRAM.run clear emptyEnv t).value
  have f := clear.frame emptyEnv t
  have hn (j : ℕ) (hj : j ≤ 2) := f.nat j (by initBanks; omega)
  have hs (j : ℕ) := f.scalar j (by initBanks)
  have info : Data G d r u := by
    have keep := hn 0 (by decide)
    exact ⟨(congrFun keep _).trans data.dim,(congrFun keep _).trans data.len,
      (congrFun keep _).trans data.count,
      fun i => (congrFun (hn 1 (by decide)) _).trans (data.src i),
      fun i => (congrFun (hn 2 (by decide)) _).trans (data.dst i),
      fun i => (congrFun (hs 0) _).trans (data.weight i),
      fun i => (congrFun (hs 4) _).trans (data.shift i)⟩
  obtain ⟨out,c₃⟩ := populate_spec pos G hr u ⟨info,rows⟩
  have g := populate.frame emptyEnv u
  have after := f.union g
  have hdr := after.nat 0 (by initBanks)
  have supply := sup.frame ((seed.frame emptyEnv s).union after)
    (by initBanks) (by initBanks) (by initBanks)
  let a := Elim.setup G d pos r hr
  have base : Packed (Elim.active n) a (RealRAM.run populate emptyEnv u).value := by
    refine ⟨fun i => le_rfl,fun _ _ => rfl,fun i hi => ?_,[],
      ⟨(congrFun hdr 3).trans empty,by simp,by simp,by simp⟩,le_rfl,rfl⟩
    exact (hi (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim
  simp only [init,seq_result,Usage.append]
  refine ⟨⟨stored_frame pool after (by initBanks) (by initBanks),out,
    flags.frame g (by initBanks),base,supply,?_,by simp,?_⟩,(congrFun hdr 1).trans data.len,
    (congrFun hdr 2).trans prec,Nat.add_le_add c₁ (Nat.add_le_add c₂ c₃)⟩
  · exact List.filter_eq_self.mpr (fun e _ => by simp [keep])
  simp [Elim.active]

end
end GraphAlgorithms.Elim.Incidence

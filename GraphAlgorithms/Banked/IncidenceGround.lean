import GraphAlgorithms.Banked.IncidenceLoop

/-! Initialize the grounded graph straight from the ordinary solver
input. The extra n edges are read from the diagonal, without writing
over the original graph or making a separate grounded edge array. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open GraphAlgorithms.Schur
variable {n m r : ℕ} {G : Graph n m} {d : Vec n} {s t : Memory} {H : Bag (n+1)}

structure Data (G : Graph n m) (d : Vec n) (r : ℕ) (s : Memory) : Prop where
  dim : s.nat 0 0 = n+1
  len : s.nat 0 1 = m
  count : s.nat 0 4 = r
  src : ∀ i : Fin m, s.nat 1 i = (G.src i).val
  dst : ∀ i : Fin m, s.nat 2 i = (G.dst i).val
  weight : Holds 0 G.weight s
  shift : Holds 4 d s

def offset : NatExpr 1 true := .sub idx (header 1)
def stage : Extended 1 := .branch (.lt idx (header 1))
  (.storeNat 16 idx (.add (.load 1 idx) (.lit 1)) ;;
    .storeNat 17 idx (.add (.load 2 idx) (.lit 1)) ;;
    .store 16 idx (.div (.load 0 idx) (.cast (header 4))))
  (.storeNat 16 idx (.add offset (.lit 1)) ;;
    .storeNat 17 idx (.lit 0) ;;
    .store 16 idx (.div (.load 4 offset) (.cast (header 4))))

def placeCopies : Extended 1 := .branch (.below .zero (.load 16 idx)) repeatEdge .skip
def insertEdge := stage ;; placeCopies
def populate : Extended 0 := .forRange (.add (header 1) (.sub (header 0) (.lit 1))) insertEdge

variable (pos : ∀ i, 0 < d i)

theorem stage_spec (hd : Data G d r s) (i : Fin (m+n)) :
    let A := grounded G d (fun j => (pos j).le)
    let z := RealRAM.run stage (push i emptyEnv) s
    z.value.nat 16 i = (A.src i).val ∧ z.value.nat 17 i = (A.dst i).val ∧
      z.value.scalar 16 i = A.weight i / r ∧ z.usage.steps ≤ 27 := by
  cases i using Fin.addCases with
  | left i =>
    simp [stage,Code.run,Test.eval,Test.read,NatExpr.eval,NatExpr.read,ScalarExpr.eval,
      ScalarExpr.read,header,idx,push,hd.len,hd.count,hd.src i,hd.dst i,hd.weight i,
      Memory.writeNat,Memory.write,grounded,Usage.append]
    change 25 ≤ 27
    decide
  | right i =>
    simp [stage,Code.run,Test.eval,Test.read,NatExpr.eval,NatExpr.read,ScalarExpr.eval,
      ScalarExpr.read,header,idx,offset,push,hd.len,hd.count,hd.shift i,
      Memory.writeNat,Memory.write,grounded,Usage.append]
    exact le_rfl

theorem insertEdge_spec (hr : 0 < r) (hd : Data G d r s) (i : Fin (m+n)) (rows : Rows H s) :
    let A := grounded G d (fun j => (pos j).le)
    let z := RealRAM.run insertEdge (push i emptyEnv) s
    Rows (H ++ copies A r hr i) z.value ∧ z.usage.steps ≤ 35 + r*72 := by
  let A := grounded G d (fun j => (pos j).le)
  let u := RealRAM.run stage (push i emptyEnv) s
  obtain ⟨x,y,wt,c⟩ := stage_spec pos hd i
  have fr := stage.frame (push i emptyEnv) s
  have before : Rows H u.value := by
    apply rows.frame fr <;> simp [stage,Code.writes,Region.union,scalarBank]
  have count : u.value.nat 0 4 = r :=
    (congrFun (fr.nat 0 (by simp [stage,Code.writes,Region.union,scalarBank])) _).trans hd.count
  have test : (Test.below .zero (.load 16 idx)).read (push i.val emptyEnv) u.value =
      decide (0 < A.weight i) := by
    change decide (0 < u.value.scalar 16 i) = _
    rw [wt,decide_eq_decide,lt_div_iff₀ (by positivity),zero_mul]
  change Rows (H ++ copies A r hr i) (RealRAM.run placeCopies (push i emptyEnv) u.value).value ∧
    u.usage.steps + (RealRAM.run placeCopies (push i emptyEnv) u.value).usage.steps ≤ _
  simp only [placeCopies,Code.run,Test.eval,test,Usage.append]
  by_cases p : 0 < A.weight i
  · rw [ite_eq_left (decide_eq_true p)]
    let e : Edge (n+1) := ⟨A.src i,A.dst i,A.weight i/r,by positivity⟩
    obtain ⟨out,tm⟩ := repeat_spec i e count before ⟨x,y,wt⟩
    refine ⟨by rw [copies,dite_eq_left p]; exact out,?_⟩
    exact (Nat.add_le_add c (Nat.add_le_add_left tm 5)).trans (by omega)
  rw [ite_eq_right (by simpa using p : ¬decide (0 < A.weight i) = true)]
  exact ⟨by simpa [copies,p] using before,(Nat.add_le_add_right c 5).trans (by omega)⟩

theorem populate_spec (G : Graph n m) (hr : 0 < r) :
    Hoare populate (fun s => Data G d r s ∧ Rows ([] : Bag (n+1)) s)
      (Rows (split (grounded G d (fun j => (pos j).le)) r hr))
      (8 + (m+n)*(37+r*72)) := by
  let A := grounded G d (fun j => (pos j).le)
  let I (i : ℕ) (t : Memory) := Data G d r t ∧
    Rows (((List.finRange (m+n)).take i).flatMap (copies A r hr)) t
  suffices h : Hoare populate (fun s => Data G d r s ∧ Rows ([] : Bag (n+1)) s)
      (I (m+n)) (8+(m+n)*(37+r*72)) by
    apply h.post
    intro t ht
    simpa [A,split,List.take_of_length_le (List.length_finRange (n := m+n)).le] using ht.2
  rw [show 37 + r*72 = (35+r*72)+2 by omega]
  apply Hoare.loop_const _ (m+n) I (35+r*72)
  · intro t h
    refine ⟨?_,by simpa [I] using h⟩
    change t.nat 0 1 + (t.nat 0 0 - 1) = _
    rw [h.1.len,h.1.dim,Nat.add_sub_cancel]
  intro i hi t ht
  obtain ⟨out,tm⟩ := insertEdge_spec pos hr ht.1 ⟨i,hi⟩ ht.2
  have f := insertEdge.frame (push i emptyEnv) t
  have hn (j : ℕ) (small : j ≤ 2) := f.nat j (by
    simp [insertEdge,stage,placeCopies,repeatEdge,addEdge,appendOne,Code.writes,scalarBank,Region.union]
    omega)
  have hw (j : ℕ) (small : j ≤ 4) := f.scalar j (by
    simp [insertEdge,stage,placeCopies,repeatEdge,addEdge,appendOne,Code.writes,scalarBank,Region.union]
    omega)
  refine ⟨⟨⟨(congrFun (hn 0 (by decide)) _).trans ht.1.dim,
    (congrFun (hn 0 (by decide)) _).trans ht.1.len,
    (congrFun (hn 0 (by decide)) _).trans ht.1.count,
    fun j => (congrFun (hn 1 (by decide)) _).trans (ht.1.src j),
    fun j => (congrFun (hn 2 (by decide)) _).trans (ht.1.dst j),
    fun j => (congrFun (hw 0 (by decide)) _).trans (ht.1.weight j),
    fun j => (congrFun (hw 4 (by decide)) _).trans (ht.1.shift j)⟩,?_⟩,tm⟩
  have lt : i < (List.finRange (m+n)).length := by simpa
  rw [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.getElem_finRange]
  exact out

end
end GraphAlgorithms.Elim.Incidence

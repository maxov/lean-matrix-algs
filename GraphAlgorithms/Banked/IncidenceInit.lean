import GraphAlgorithms.Banked.IncidenceStep

/-! Paid initialization of row lengths, deletion flags and split copies.
The multiplicity is read at natural header cell 4. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
variable {n m r : ℕ} {G : Graph n m} {s : Memory} {H : Bag n}

def clear : Extended 0 := .forRange (header 0)
  (.storeNat 21 idx (.lit 0) ;; .storeNat 23 idx (.lit 0))

theorem clear_spec (n : ℕ) :
    Hoare clear (fun s => s.nat 0 0 = n)
      (fun s => Rows ([] : Bag n) s ∧ Marked (∅ : Finset (Fin n)) s) (3+n*8) := by
  let I (i : ℕ) (s : Memory) := s.nat 0 0 = n ∧ ∀ j < i, s.nat 21 j = 0 ∧ s.nat 23 j = 0
  suffices h : Hoare clear (fun s => s.nat 0 0 = n) (I n) (3+n*8) by
    apply h.post
    rintro t ⟨dim,rows⟩
    refine ⟨⟨dim,fun i => ⟨(rows i i.isLt).1,?_⟩⟩,fun i => ?_⟩
    · simp [star]
    simpa using (rows i i.isLt).2
  apply Hoare.loop_const _ n I 6
  · exact fun _ h => ⟨h,h,by simp⟩
  intro i _ t ht
  refine ⟨⟨ht.1,fun j hj => ?_⟩,le_rfl⟩
  change (t.writeNat 21 i 0 |>.writeNat 23 i 0).nat 21 j = _ ∧
    (t.writeNat 21 i 0 |>.writeNat 23 i 0).nat 23 j = _
  by_cases eq : j = i
  · simp [eq,Memory.writeNat]
  simpa [Memory.writeNat,eq] using ht.2 j (by omega)

def repeatEdge : Extended 1 := .forRange (header 4) (addEdge 1)

theorem repeat_spec (i : ℕ) (e : Edge n) (hr : s.nat 0 4 = r)
    (rows : Rows H s) (cell : RAM.Cell s i e) :
    let a := RealRAM.run repeatEdge (push i emptyEnv) s
    Rows (H ++ List.replicate r e) a.value ∧ a.usage.steps ≤ 3+r*72 := by
  let I (j : ℕ) (t : Memory) := Rows (H ++ List.replicate j e) t ∧ RAM.Cell t i e
  have loop : Hoare repeatEdge (· = s) (I r) (3+r*72) (push i emptyEnv) := by
    apply Hoare.loop_const _ _ I 70
    · rintro _ rfl
      exact ⟨hr,by simpa [I] using And.intro rows cell⟩
    intro j _ t ht
    let env := push j (push i emptyEnv)
    obtain ⟨p,tm⟩ := add_spec (1 : Fin 2) env ht.1 ht.2
    have f := (addEdge (1 : Fin 2)).frame env t
    refine ⟨⟨?_,?_⟩,tm⟩
    · rw [show List.replicate (j+1) e = List.replicate j e ++ [e] by
        simpa using (List.replicate_add j 1 e),← List.append_assoc]
      exact p
    · change RAM.Cell (RealRAM.run (addEdge 1) env t).value i e
      unfold RAM.Cell
      rw [f.nat 16, f.nat 17, f.scalar 16]
      · exact ht.2
      all_goals simp [addEdge,appendOne,Code.writes,Region.union,scalarBank]
  exact ⟨(loop s rfl).1.1,(loop s rfl).2⟩

def loadEdge : Extended 1 :=
  .storeNat 16 idx (.load 1 idx) ;;
  .storeNat 17 idx (.load 2 idx) ;;
  .store 16 idx (.div (.load 0 idx) (.cast (header 4)))
def copyEdge : Extended 1 :=
  .branch (.below .zero (.load 0 idx)) (loadEdge ;; repeatEdge) .skip

theorem copy_spec (i : Fin m) (hr : 0 < r) (count : s.nat 0 4 = r)
    (input : G.Stored s) (rows : Rows H s) :
    let a := RealRAM.run copyEdge (push i emptyEnv) s
    Rows (H ++ copies G r hr i) a.value ∧ a.usage.steps ≤ 24+r*72 := by
  have test : (Test.below .zero (.load 0 idx)).read (push i.val emptyEnv) s =
      decide (0 < G.weight i) :=
    congrArg (fun v => decide ((0:ℝ) < v)) (input.weight i)
  simp only [copyEdge,Code.run,Test.eval,test,Usage.append]
  by_cases pos : 0 < G.weight i
  · rw [ite_eq_left (decide_eq_true pos)]
    let e : Edge n := ⟨G.src i,G.dst i,G.weight i/r,by positivity⟩
    let t := (RealRAM.run loadEdge (push i emptyEnv) s).value
    have f := loadEdge.frame (push i emptyEnv) s
    have h : Rows H t := by
      apply rows.frame f <;> simp [loadEdge,Code.writes,Region.union,scalarBank]
    have data : RAM.Cell t i e := by
      simp [t,e,RAM.Cell,loadEdge,Code.run,idx,header,push,NatExpr.eval,ScalarExpr.eval,
        NatExpr.read,ScalarExpr.read,Memory.writeNat,Memory.write,count,input.src i,
        input.dst i,input.weight i]
    have cnt : t.nat 0 4 = r := count
    obtain ⟨p,tm⟩ := repeat_spec i e cnt h data
    refine ⟨by rw [copies,dite_eq_left pos]; exact p,?_⟩
    change 5 + (16 + (RealRAM.run repeatEdge (push i emptyEnv) t).usage.steps) ≤ 24+r*72
    omega
  rw [ite_eq_right (by simpa using pos : ¬decide (0 < G.weight i) = true)]
  exact ⟨by simpa [copies,pos] using rows,show 5 ≤ 24+r*72 by omega⟩

def load : Extended 0 := .forRange (header 1) copyEdge
def build := clear ;; load
def buildTime (n m r : ℕ) := (3+n*8) + (3+m*(26+r*72))

theorem load_spec (G : Graph n m) (hr : 0 < r) :
    Hoare load (fun s => G.Stored s ∧ s.nat 0 4 = r ∧ Rows ([] : Bag n) s)
      (Rows (split G r hr)) (3+m*(26+r*72)) := by
  let I (i : ℕ) (t : Memory) := G.Stored t ∧ t.nat 0 4 = r ∧
    Rows (((List.finRange m).take i).flatMap (copies G r hr)) t
  suffices h : Hoare load (fun s => G.Stored s ∧ s.nat 0 4 = r ∧ Rows ([] : Bag n) s)
      (I m) (3+m*(26+r*72)) by
    apply h.post
    intro t ht
    simpa [split,List.take_of_length_le (List.length_finRange (n := m)).le] using ht.2.2
  rw [show 26 + r*72 = (24+r*72)+2 by omega]
  apply Hoare.loop_const _ m I (24+r*72)
  · exact fun _ h => ⟨h.1.edges, by simpa [I] using h⟩
  intro i hi t ht
  obtain ⟨newRows,tm⟩ := copy_spec ⟨i,hi⟩ hr ht.2.1 ht.1 ht.2.2
  have f := copyEdge.frame (push i emptyEnv) t
  have hn (j : ℕ) (small : j ≤ 2) := f.nat j (by
    simp [copyEdge,loadEdge,repeatEdge,addEdge,appendOne,Code.writes,scalarBank,Region.union]
    omega)
  have hw := f.scalar 0 (by
    simp [copyEdge,loadEdge,repeatEdge,addEdge,appendOne,Code.writes,scalarBank,Region.union])
  refine ⟨⟨⟨(congrFun (hn 0 (by decide)) _).trans ht.1.vertices,
    (congrFun (hn 0 (by decide)) _).trans ht.1.edges,
    fun j => (congrFun (hn 1 (by decide)) _).trans (ht.1.src j),
    fun j => (congrFun (hn 2 (by decide)) _).trans (ht.1.dst j),
    fun j => (congrFun hw _).trans (ht.1.weight j)⟩,
    (congrFun (hn 0 (by decide)) _).trans ht.2.1,?_⟩,tm⟩
  have lt : i < (List.finRange m).length := by simpa
  rw [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.getElem_finRange]
  exact newRows

theorem build_spec (G : Graph n m) (hr : 0 < r) :
    Hoare build (fun s => G.Stored s ∧ s.nat 0 4 = r)
      (fun s => Rows (split G r hr) s ∧ Marked (∅ : Finset (Fin n)) s)
      (buildTime n m r) := by
  intro s h
  obtain ⟨⟨rows,flags⟩,tc⟩ := clear_spec n s h.1.vertices
  let t := (RealRAM.run clear emptyEnv s).value
  have f := clear.frame emptyEnv s
  have input : G.Stored t := by
    have hn (j : ℕ) (hj : j ≤ 2) := f.nat j (by simp [clear,Code.writes,Region.union]; omega)
    exact ⟨(congrFun (hn 0 (by decide)) _).trans h.1.vertices,
      (congrFun (hn 0 (by decide)) _).trans h.1.edges,
      fun j => (congrFun (hn 1 (by decide)) _).trans (h.1.src j),
      fun j => (congrFun (hn 2 (by decide)) _).trans (h.1.dst j),
      fun j => (congrFun (f.scalar 0 (by simp [clear,Code.writes,Region.union])) _).trans
        (h.1.weight j)⟩
  obtain ⟨out,tl⟩ := load_spec G hr t ⟨input,(congrFun (f.nat 0 (by
    simp [clear,Code.writes,Region.union])) _).trans h.2,rows⟩
  exact ⟨⟨out,flags.frame (load.frame emptyEnv t) (by
    simp [load,copyEdge,loadEdge,repeatEdge,addEdge,appendOne,Code.writes,scalarBank,
      Region.union])⟩,Nat.add_le_add tc tl⟩

end
end GraphAlgorithms.Elim.Incidence

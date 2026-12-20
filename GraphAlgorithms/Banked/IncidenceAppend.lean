import GraphAlgorithms.Banked.Incidence

/-! Two constant-time writes to append a non-loop edge. Addresses use
the row length local to each vertex. There is no global free-list scan. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
variable {n d : ℕ} {s t : Memory} {x y z : Fin n} {l H : Bag n} {e : Edge n}

def put (s : Memory) (x y : Fin n) (w : ℝ) :=
  let p := s.nat 21 x
  ((s.writeNat 22 (addr x p) y).write 22 (addr x p) w).writeNat 21 x (p+1)

theorem Row.other_row (h : Row x l s) (ne : x ≠ y) (z : Fin n) (w : ℝ) :
    Row x l (put s y z w) := by
  have diff : x.val ≠ y.val := mt Fin.ext ne
  refine ⟨by simp [put,Memory.write,Memory.writeNat,diff,h.len],?_⟩
  intro i hi
  have disj : addr x i ≠ addr y (s.nat 21 y) :=
    fun eq => ne (addr_unique x y _ _ eq).1
  simpa [put,Memory.write,Memory.writeNat,disj] using h.cells i hi

theorem Row.extend (h : Row x l s) (e : Edge n) :
    Row x (l ++ [e]) (put s x (other x e) e.w) := by
  refine ⟨by simp [put,Memory.writeNat,h.len],?_⟩
  intro i hi
  by_cases lt : i < l.length
  · have disj : addr x i ≠ addr x l.length :=
      fun eq => lt.ne (addr_unique x x _ _ eq).2
    simpa [put,Memory.write,Memory.writeNat,h.len,disj,List.getElem_append_left lt]
      using h.cells i lt
  simp only [List.length_append,List.length_singleton] at hi
  have eq : i = l.length := by omega
  subst i
  simp [put,Memory.write,Memory.writeNat,h.len]

def deposit (s : Memory) (e : Edge n) :=
  if e.a = e.b then s else put (put s e.a e.b e.w) e.b e.a e.w

theorem Rows.deposit (h : Rows H s) (e : Edge n) :
    Rows (H ++ [e]) (Incidence.deposit s e) := by
  by_cases eq : e.a = e.b
  · rw [Incidence.deposit,ite_eq_left eq]
    exact ⟨h.dim,fun i => by simpa [star,touches,eq] using h.row i⟩
  rw [Incidence.deposit,ite_eq_right eq]
  refine ⟨h.dim,fun i => ?_⟩
  by_cases a : i = e.a
  · subst i
    have p := ((h.row e.a).extend e).other_row eq e.a e.w
    simpa [star,touches,eq,other] using p
  by_cases b : i = e.b
  · subst i
    have p := ((h.row e.b).other_row a e.b e.w).extend e
    simpa [star,touches,eq,other,a] using p
  simpa [star,touches,a,b] using ((h.row i).other_row a e.b e.w).other_row b e.a e.w

def key (bank : ℕ) (j : Fin d) : NatExpr d true := .load bank (.index j)
def dest (bank : ℕ) (j : Fin d) : NatExpr d true :=
  .add (key bank j) (.mul (header 0) (.load 21 (key bank j)))

def appendOne (a b : ℕ) (j : Fin d) : Extended d :=
  .storeNat 22 (dest a j) (key b j) ;;
  .store 22 (dest a j) (.load 16 (.index j)) ;;
  .storeNat 21 (key a j) (.add (.load 21 (key a j)) (.lit 1))

def addEdge (j : Fin d) : Extended d :=
  .branch (.eq (key 16 j) (key 17 j)) .skip (appendOne 16 17 j ;; appendOne 17 16 j)

theorem add_spec (j : Fin d) (env : Env d) (h : Rows H s) (read : RAM.Cell s (env j) e) :
    let r := RealRAM.run (addEdge j) env s
    Rows (H ++ [e]) r.value ∧ r.usage.steps ≤ 70 := by
  have test : (Test.eq (key 16 j) (key 17 j)).read env s = decide (e.a = e.b) := by
    simp [key,Test.read,NatExpr.read,read.1,read.2.1,Fin.ext_iff]
  have left : (RealRAM.run (appendOne 16 17 j) env s).value = put s e.a e.b e.w := by
    simp [appendOne,dest,key,header,Code.run,NatExpr.eval,ScalarExpr.eval,NatExpr.read,
      ScalarExpr.read,Memory.writeNat,Memory.write,read.1,read.2.1,read.2.2,h.dim,addr,put]
  have right : (RealRAM.run (appendOne 17 16 j) env (put s e.a e.b e.w)).value =
      put (put s e.a e.b e.w) e.b e.a e.w := by
    simp [appendOne,dest,key,header,Code.run,NatExpr.eval,ScalarExpr.eval,NatExpr.read,
      ScalarExpr.read,Memory.writeNat,Memory.write,read.1,read.2.1,read.2.2,h.dim,addr,put]
  have spec := h.deposit e
  unfold deposit at spec
  simp only [addEdge,Code.run,Test.eval,test,Usage.append,left]
  split
  · rename_i yes
    rw [ite_eq_left (of_decide_eq_true yes)] at spec
    exact ⟨spec,show 6 ≤ 70 by decide⟩
  · rename_i no
    rw [ite_eq_right (by simpa using no)] at spec
    exact ⟨right.symm ▸ spec,le_rfl⟩

def scatter : Extended 0 := .forRange Quantile.count (addEdge 0)

theorem scatter_spec (B : RAM.Block n) :
    Hoare scatter (fun s => Rows H s ∧ (RAM.Target n).holds B s)
      (Rows (H ++ List.ofFn B.data)) (3 + B.n * 72) := by
  let L := List.ofFn B.data
  let I (i : ℕ) (s : Memory) := Rows (H ++ L.take i) s ∧ (RAM.Target n).holds B s
  have endEq : L.take B.n = L := List.take_of_length_le (by simp [L])
  suffices p : Hoare scatter (fun s => Rows H s ∧ (RAM.Target n).holds B s)
      (I B.n) (3 + B.n * 72) by
    exact p.post fun t ht => by simpa only [endEq] using ht.1
  apply Hoare.loop_const _ _ I 70
  · rintro s ⟨h,c⟩
    exact ⟨c.1,by simpa [I] using And.intro h c⟩
  intro i hi s hs
  have len : i < L.length := by simpa [L] using hi
  have cell : RAM.Cell s i L[i] := by simpa [L] using hs.2.2 ⟨i,hi⟩
  obtain ⟨q,tm⟩ := add_spec (0 : Fin 1) (push i emptyEnv) hs.1 cell
  have f := (addEdge (0 : Fin 1)).frame (push i emptyEnv) s
  refine ⟨⟨?_,(congrFun (f.nat 8 ?_) 0).trans hs.2.1,fun j => ?_⟩,tm⟩
  · simpa only [List.take_succ_eq_append_getElem len,List.append_assoc] using q
  · simp [addEdge,appendOne,Code.writes,Region.union,scalarBank]
  · unfold RAM.Cell
    rw [f.nat 16, f.nat 17, f.scalar 16]
    · exact hs.2.2 j
    all_goals simp [addEdge,appendOne,Code.writes,Region.union,scalarBank]

end
end GraphAlgorithms.Elim.Incidence

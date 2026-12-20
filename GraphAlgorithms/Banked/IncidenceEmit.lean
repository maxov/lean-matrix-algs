import GraphAlgorithms.IncidenceColumn
import GraphAlgorithms.Banked.IncidenceTape

/-! Materialize projected operations in the query solver's own banks. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open MatrixAlgorithms.SparseFactor
variable {n : ℕ} {a : Store (n+1)} {k : Fin n} {s : Memory} {ops : List (Edit n)}

variable {t : Memory}

structure Table (ops : List (Edit n)) (s : Memory) : Prop where
  count : s.nat 0 3 = ops.length
  dst : ∀ i (hi : i < ops.length), s.nat 3 i = ops[i].dst.val
  src : ∀ i (hi : i < ops.length), s.nat 4 i = ops[i].src.val
  weight : ∀ i (hi : i < ops.length), s.scalar 3 i = ops[i].weight

theorem Table.keep {a : BankId} (h : Table ops s) (f : ScalarFrame a s t) (ha : 3 ≠ a) :
    Table ops t :=
  ⟨by rw [f.nat,h.count], fun i hi => by rw [f.nat,h.dst i hi],
    fun i hi => by rw [f.nat,h.src i hi],fun i hi => by rw [f.scalar 3 ha,h.weight i hi]⟩

def appendOp (s : Memory) (q : ℕ) (e : Edit n) :=
  (((s.write 3 q e.weight).writeNat 3 q e.dst).writeNat 4 q e.src).writeNat 0 3 (q+1)

theorem Table.append_edit (h : Table ops s) (e : Edit n) :
    Table (ops ++ [e]) (appendOp s ops.length e) := by
  constructor
  · simp [appendOp,Memory.writeNat]
  all_goals
    intro i hi
    by_cases lt : i < ops.length
    · simp only [List.getElem_append_left lt]
      simp [appendOp,Memory.writeNat,Memory.write,lt.ne,
        h.dst i lt,h.src i lt,h.weight i lt]
    · simp only [List.length_append,List.length_singleton] at hi
      have : i = ops.length := by omega
      subst i
      simp [appendOp,Memory.writeNat,Memory.write]

def total {d : ℕ} : ScalarExpr d true := .load 12 Quantile.count
def writeOp : Extended 1 :=
  .store 3 (header 3) (.div (.load 9 idx) total) ;;
  .storeNat 3 (header 3) (.sub (.load 9 idx) (.lit 1)) ;;
  .storeNat 4 (header 3) (.sub pivot (.lit 1)) ;;
  .storeNat 0 (.lit 3) (.add (header 3) (.lit 1))
def emitOp : Extended 1 := .branch (.eq (.load 9 idx) (.lit 0)) .skip writeOp
def emitOps := Code.forRange Quantile.count emitOp
def save : Extended 0 := .store 1 (.sub pivot (.lit 1)) (.mul (.cast (.lit 2)) total)
def output := Quantile.scan false ;; emitOps ;; save

def Header (s t : Memory) := ∀ j : ℕ, j ≠ 3 → t.nat 0 j = s.nat 0 j

structure EmitState (a : Store (n+1)) (k : Fin n) (ops : List (Edit n))
    (s t : Memory) : Prop where
  head : Header s t
  table : Table ops t
  chosen : t.nat 18 0 = k.succ.val
  len : t.nat 8 0 = degree a.edges k.succ
  endpointAt : ∀ i : Fin (degree a.edges k.succ), t.nat 9 i = (endpoint a.edges k.succ i).val
  weightAt : Holds 9 (weights a.edges k.succ) t
  denom : t.scalar 12 (t.nat 8 0) = a.pivot k.succ

theorem emitOp_spec (i : Fin (degree a.edges k.succ)) :
    Hoare emitOp (EmitState a k ops s)
      (EmitState a k (ops ++ (copyOp a k i).toList) s) 34 (push i emptyEnv) := by
  intro t h
  have test : (Test.eq (.load 9 idx) (.lit 0) : Test 1 true).read (push i emptyEnv) t =
      decide (endpoint a.edges k.succ i = 0) := by
    change decide (t.nat 9 i = 0) = _
    rw [h.endpointAt,decide_eq_decide,Fin.ext_iff]; rfl
  simp only [emitOp,Code.run,Test.eval,test,Usage.append]
  by_cases z : endpoint a.edges k.succ i = 0
  · rw [ite_eq_left (decide_eq_true z)]
    exact ⟨by simpa [copyOp,z] using h,show 5 ≤ 34 by decide⟩
  let e : Edit n := ⟨(endpoint a.edges k.succ i).pred z,k,
    weights a.edges k.succ i / a.pivot k.succ,fun eq =>
    (endpoint_ok _ _ i).1 (by simpa using congrArg Fin.succ eq)⟩
  rw [ite_eq_right (by simpa using z : ¬decide (endpoint a.edges k.succ i = 0) = true),
    show copyOp a k i = some e by simp [copyOp,e,z]]
  refine ⟨?_,le_rfl⟩
  change EmitState a k (ops ++ [e]) s (RealRAM.run writeOp (push i emptyEnv) t).value
  have eq : (RealRAM.run writeOp (push i emptyEnv) t).value = appendOp t ops.length e := by
    simp [appendOp,writeOp,Code.run,NatExpr.eval,ScalarExpr.eval,
      NatExpr.read,ScalarExpr.read,pivot,total,Quantile.count,idx,header,push,Memory.write,
      Memory.writeNat,h.chosen,h.denom,h.endpointAt i,h.weightAt i,h.table.count,e]
  rw [eq]
  refine ⟨?_,h.table.append_edit e,h.chosen,h.len,h.endpointAt,h.weightAt,h.denom⟩
  intro j hj
  simpa [appendOp,Memory.writeNat,hj] using! h.head j hj

theorem emitOps_spec :
    Hoare emitOps (EmitState a k ops s) (EmitState a k (ops ++ rawColumn a k) s)
      (3 + degree a.edges k.succ * 36) := by
  let l := List.finRange (degree a.edges k.succ)
  let I := fun i => EmitState a k (ops ++ (l.take i).filterMap (copyOp a k)) s
  suffices h : Hoare emitOps (EmitState a k ops s) (I l.length) (3 + l.length * 36) by
    simp only [I,List.take_length] at h
    simpa only [l,List.length_finRange] using! h
  apply Hoare.loop_const _ _ I 34
  · intro t h; exact ⟨by simpa [l] using! h.len,by simpa [I] using h⟩
  intro i hi
  have one (j) : [j].filterMap (copyOp a k) = (copyOp a k j).toList := by
    rw [List.filterMap_cons]
    cases copyOp a k j <;> rfl
  simp only [I,List.take_succ_eq_append_getElem hi,List.filterMap_append,← List.append_assoc,one]
  simp only [l,List.getElem_finRange]
  exact emitOp_spec ⟨i,by simpa [l] using hi⟩

theorem output_spec {M : ℕ} {w : Supply (n+1) M} {le : a.edges.length ≤ M}
    (zero : a.diag k.succ = 0) (chosen : s.nat 18 0 = k.succ.val)
    (src : (RAM.Source (n+1)).holds (input w k.succ le) s)
    (table : Table ops s) :
    let r := RealRAM.run output emptyEnv s
    Header s r.value ∧ Table (ops ++ rawColumn a k) r.value ∧
    (∀ i : Fin n, r.value.scalar 1 i =
      if i = k then 2 * a.pivot k.succ else s.scalar 1 i) ∧
    r.usage.steps ≤ 20 + degree a.edges k.succ * 47 := by
  let b := input w k.succ le
  let u := RealRAM.run (Quantile.scan false) emptyEnv s
  obtain ⟨tab,c,_⟩ := Quantile.scan_spec b.input false s src.1
  have f := (Quantile.scan false).frame emptyEnv s
  have sf : ScalarFrame 12 s u.value := by
    refine ⟨funext fun j => f.nat j ?_,fun j hj => f.scalar j ?_⟩
    · simp [Quantile.scan,Quantile.scanBody,Code.writes,Region.union,scalarBank]
    simp [Quantile.scan,Quantile.scanBody,Code.writes,Region.union,scalarBank,hj]
  have init : EmitState a k ops s u.value := by
    refine ⟨fun j _ => congrFun (congrFun sf.nat 0) j,table.keep sf (by decide),
      (congrFun (congrFun sf.nat 18) _).trans chosen,tab.size,
      fun i => (congrFun (congrFun sf.nat 9) _).trans (src.2 i),sf.keep (by decide) src.1.2.2.1,?_⟩
    rw [tab.size,tab.cumulative _ le_rfl,Quantile.last,Store.pivot,zero,zero_add]
    rfl
  let v := RealRAM.run emitOps emptyEnv u.value
  obtain ⟨done,d⟩ := emitOps_spec u.value init
  have keep : v.value.scalar 1 = s.scalar 1 :=
    ((emitOps.frame emptyEnv u.value).scalar 1 (by
      simp [emitOps,emitOp,writeOp,Code.writes,Region.union,scalarBank])).trans (sf.scalar 1 (by decide))
  have val : (RealRAM.run save emptyEnv v.value).value = v.value.write 1 k (2 * a.pivot k.succ) := by
    change v.value.write 1 (v.value.nat 18 0 - 1) ((↑(2:ℕ) : ℝ) *
      v.value.scalar 12 (v.value.nat 8 0)) = _
    rw [done.chosen,done.denom]
    simp
  refine ⟨done.head,done.table.keep ((ScalarFrame.refl _ _).write _ _) (by decide),?_,
    (Nat.add_le_add c (Nat.add_le_add d (show (RealRAM.run save emptyEnv v.value).usage.steps ≤ 11
      from le_rfl))).trans ?_⟩
  · intro i
    change (RealRAM.run save emptyEnv v.value).value.scalar 1 i = _
    rw [val]
    simp [Memory.write,Function.update_apply,keep,Fin.ext_iff]
  change 6 + degree a.edges k.succ * 11 + _ ≤ _
  omega

end
end GraphAlgorithms.Elim.Incidence

import GraphAlgorithms.Banked.IncidenceAppend

/-! Compact a single pivot row into the contiguous input the clique
sampler consumes. Count stale records in the runtime bound. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n : ℕ} {s : Memory} {D : Finset (Fin n)} {H : Bag n} {k : Fin n}

def pivot {d : ℕ} : NatExpr d true := .load 18 (.lit 0)
def position : NatExpr 1 true := .add pivot (.mul (header 0) idx)
def neighbor : NatExpr 1 true := .load 22 position
def active : Test 1 true := .eq (.load 23 neighbor) (.lit 0)
def accept : Extended 1 :=
  .storeNat 9 Quantile.count neighbor ;;
  .store 9 Quantile.count (.load 22 position) ;;
  .storeNat 8 (.lit 0) (.add Quantile.count (.lit 1))
def visit : Extended 1 := .branch active accept .skip
def readRow : Extended 0 :=
  .storeNat 8 (.lit 0) (.lit 0) ;; .forRange (.load 21 pivot) visit

structure Buffer (k : Fin n) (L : Bag n) (s : Memory) : Prop where
  len : s.nat 8 0 = L.length
  cells : ∀ i (hi : i < L.length),
    s.nat 9 i = (other k L[i]).val ∧ s.scalar 9 i = L[i].w

theorem Buffer.append {L : Bag n} (h : Buffer k L s) (e : Edge n) :
    Buffer k (L ++ [e])
      (((s.writeNat 9 L.length (other k e).val).write 9 L.length e.w).writeNat 8 0 (L.length+1)) := by
  refine ⟨by simp [Memory.writeNat],?_⟩
  intro i hi
  by_cases lt : i < L.length
  · simpa [Memory.write,Memory.writeNat,lt.ne,List.getElem_append_left lt] using h.cells i lt
  simp only [List.length_append,List.length_singleton] at hi
  have eq : i = L.length := by omega
  subst i
  simp [Memory.write,Memory.writeNat]

structure Ready (D : Finset (Fin n)) (H : Bag n) (k : Fin n) (s : Memory) : Prop where
  rows : Rows H s
  flags : Marked D s
  chosen : s.nat 18 0 = k.val

theorem visit_spec (i : ℕ) (hi : i < (star H k).length) {L : Bag n}
    (h : Ready D H k s) (buf : Buffer k L s) :
    let r := RealRAM.run visit (push i emptyEnv) s
    Ready D H k r.value ∧ Buffer k (L ++ [(star H k)[i]].filter (eligible D k)) r.value ∧
    r.usage.steps ≤ 40 := by
  let e := (star H k)[i]
  have f := visit.frame (push i emptyEnv) s
  have keep : Ready D H k (RealRAM.run visit (push i emptyEnv) s).value := by
    refine ⟨h.rows.frame f ?_ ?_ ?_ ?_,h.flags.frame f ?_,(congrFun (f.nat 18 ?_) 0).trans h.chosen⟩
    all_goals simp [visit,accept,Code.writes,Region.union,scalarBank]
  refine ⟨keep,?_⟩
  obtain ⟨a,b⟩ := (h.rows.row k).cells i hi
  have test : active.read (push i emptyEnv) s = eligible D k e := by
    change decide (s.nat 23 (s.nat 22 (s.nat 18 0 + s.nat 0 0 * i)) = 0) = _
    rw [h.chosen,h.rows.dim,← addr,a,h.flags]
    simp [eligible,e]
  have val : (RealRAM.run accept (push i emptyEnv) s).value =
      ((s.writeNat 9 L.length (other k e).val).write 9 L.length e.w).writeNat 8 0 (L.length+1) := by
    unfold addr at a b
    simp [accept,Code.run,neighbor,position,pivot,idx,header,Quantile.count,push,NatExpr.eval,
      ScalarExpr.eval,NatExpr.read,ScalarExpr.read,Memory.writeNat,Memory.write,h.chosen,
      h.rows.dim,buf.len,a,b,e]
  change Buffer k (L ++ [e].filter (eligible D k)) _ ∧ _
  simp only [visit,Code.run,Test.eval,test,Usage.append,List.filter_cons,List.filter_nil]
  split
  · exact ⟨by rw [val]; exact buf.append e,le_rfl⟩
  · exact ⟨by simpa using buf,show 12 ≤ 40 by decide⟩

theorem read_spec (fresh : k ∉ D) :
    Hoare readRow (Ready D H k) (Buffer k (star (live D H) k)) (7 + degree H k * 42) := by
  let L := star H k
  let I (i : ℕ) (t : Memory) := Ready D H k t ∧ Buffer k ((L.take i).filter (eligible D k)) t
  suffices p : Hoare readRow (Ready D H k) (I L.length) (3 + (4 + L.length * 42)) by
    apply p.weaken (fun _ => id) _ (by unfold L degree; omega)
    intro t ht
    simpa only [List.take_length,L,gather D H k fresh] using ht.2
  have start : Hoare (Code.storeNat (ext := true) 8 (.lit 0) (.lit 0))
      (Ready D H k) (I 0) 3 := by
    intro s hs
    exact ⟨⟨⟨⟨hs.rows.dim,fun i => ⟨(hs.rows.row i).len,(hs.rows.row i).cells⟩⟩,
      hs.flags,hs.chosen⟩,rfl,by simp⟩,le_rfl⟩
  apply start.seq
  apply Hoare.loop_const (.load 21 pivot) L.length I 40
  · intro s hs
    change s.nat 21 (s.nat 18 0) = L.length ∧ _
    rw [hs.1.chosen]
    exact ⟨(hs.1.rows.row k).len,hs⟩
  intro i hi s hs
  have eq : (L.take (i+1)).filter (eligible D k) =
      (L.take i).filter (eligible D k) ++ [L[i]].filter (eligible D k) := by
    rw [List.take_succ_eq_append_getElem hi,List.filter_append]
  unfold I
  rw [eq]
  obtain ⟨r,c,tm⟩ := visit_spec i hi hs.1 hs.2
  exact ⟨⟨r,c⟩,tm⟩

end
end GraphAlgorithms.Elim.Incidence

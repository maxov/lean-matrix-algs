import Algorithms.Graph.Connectivity.Visit
import Algorithms.Machine.RAM.FoldList

/-! Visit the tournament permutation backwards, reusing its rank and
tree workspace for the forest. The order array survives for another scan. -/
noncomputable section
namespace GraphAlgorithms.Kruskal
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w : ℕ} {G : Graph n m} {s u : D} {cut : ℝ} {xs : List (Fin m)}

def Items (xs : List (Fin m)) (s : D) :=
  OutputsSlice s.mem (COO.width m) (xs.reverse.map fun i => Sum.inl (β := ℝ) i.val)

theorem Items.tail {e : Fin m} (h : Items (e::xs) s) :
    s.mem (COO.width m + xs.length) = .inl e.val ∧ Items xs s := by
  rw [Items,List.reverse_cons,List.map_append] at h
  obtain ⟨tail,head⟩ := splitCells h
  rw [List.length_map,List.length_reverse,List.map_cons,outputsSlice_cons] at head
  exact ⟨head.1,tail⟩

theorem Items.keep (h : Items xs s) (size : xs.length ≤ m) (fr : Outside s u (forest m) n) :
    Items xs u := by
  apply Record.keepSlice h
  intro i _ hi
  rw [List.length_map,List.length_reverse] at hi
  exact fr _ (.inl (by unfold forest; omega))

def body : Block := .seq fetch visit

def scanEdges : Block :=
  .seq UnionFind.init <| .seq (.op (.copy 3 2)) <| .seq (.op (.const 20 (.rational 0)))
    (.loop (belowLength 0 3) body)

def scanTime (n m : ℕ) := 1+(n*6+2)+(1+(1+(m*(9+(UnionFind.unionTime n+4)+2)+2)))

private theorem header_keep {c : Block} {b : ℕ} (h : Header m cut s) (run : ExecWithin w c s u b)
    (safe : ∀ i : Reg, (i.val ≤ 7 ∧ i ≠ 3 ∨ i = 19) →
      c.ops.all fun o => decide (Frame.destination o ≠ some i)) :
    Header m cut u :=
  ⟨(Frame.saved run 0 (safe _ (by decide))).trans h.zero,
   (Frame.saved run 1 (safe _ (by decide))).trans h.one,
   (Frame.saved run 2 (safe _ (by decide))).trans h.len,
   (Frame.saved run 4 (safe _ (by decide))).trans h.order,
   (Frame.saved run 5 (safe _ (by decide))).trans h.dst,
   (Frame.saved run 6 (safe _ (by decide))).trans h.weight,
   (Frame.saved run 7 (safe _ (by decide))).trans h.src,
   (Frame.saved run 19 (safe _ (by decide))).trans h.lo⟩

theorem scan_spec (h : Header m cut s) (arr : Arrays G s) (items : Items xs s)
    (size : xs.length = m) (len : s.regs 17 = .inl n) (base : s.regs 18 = .inl (forest m))
    (wide : 2*n < 2^w) (room : forest m+n < 2^w) :
    let x := sweep G cut xs
    ∃ t, ExecWithin w scanEdges s t (scanTime n m) ∧
      UnionFind.Table x.sets (forest m) w t ∧ t.regs 20 = .inr x.level ∧
      Header m cut t ∧ Outside s t (forest m) n := by
  intro x
  have fit : m < 2^w := by unfold forest at room; omega
  have below : forest m < 2^w := by omega
  obtain ⟨a,init,tab,rest⟩ := UnionFind.init_spec len base h.one wide room.le
  have count := (Frame.saved init.within 2 (by decide)).trans h.len
  have set := exec_copy (dst := 3) count fit
  let b := (a.set 3 (.inl m)).set 20 (.inr 0)
  have setup : Exec w (.seq UnionFind.init (.seq (.op (.copy 3 2)) (.op (.const 20 (.rational 0)))))
      s b (1+(n*6+2)+(1+1)) := init.seq (set.seq exec_zero)
  let I (ys : List (Fin m)) (y : State n) (d : D) := Header m cut d ∧
    UnionFind.Table y.sets (forest m) w d ∧ d.regs 20 = .inr y.level ∧
    d.regs 3 = .inl ys.length ∧ ys.length ≤ m ∧ Items ys s ∧ Outside s d (forest m) n
  have start : I xs (Kruskal.start n) b :=
    ⟨header_keep h setup.within (by decide),tab.keep rfl rfl rfl,rfl,by rw [size]; rfl,
      size.le,items,rest⟩
  have guard (ys y d) (g : I ys y d) :
      (belowLength 0 3).eval w d = some (!ys.isEmpty) := by
    obtain ⟨h,_,_,cursor,le,_⟩ := g
    have cmp := wordLt_eval (Nat.two_pow_pos w) (le.trans_lt fit) h.zero cursor
    cases ys <;> simpa using cmp
  have next (e ys y d) (g : I (e::ys) y d) :
      ∃ t, ExecWithin w body d t (9+(UnionFind.unionTime n+4)) ∧ I ys (step G cut y e) t := by
    obtain ⟨hdr,table,level,cursor,le,pending,fr⟩ := g
    obtain ⟨edge,tail⟩ := pending.tail
    rw [List.length_cons] at le cursor
    have mat := arr.keep fr (by unfold forest COO.width COO.height COO.weights COO.columns; omega)
      (by unfold forest COO.width COO.height COO.weights; omega)
      (by unfold forest COO.width COO.height; omega)
    obtain ⟨v,read,k,src,dst,weight⟩ := fetch_spec hdr mat (by omega) below le cursor e
      ((fr _ (.inl (by unfold forest; omega))).trans edge)
    have f := Frame.scratch read.within {3,8,9,10,11,15} (by decide)
    have data := table.keep (f.reg _ (by decide)) (f.reg _ (by decide)) f.mem_eq
    obtain ⟨t,run,out,new,r⟩ := visit_spec (G := G) e data ((f.reg 19 (by decide)).trans hdr.lo)
      ((f.reg 20 (by decide)).trans level) src dst weight
    have all : ExecWithin w body d t (9+(UnionFind.unionTime n+4)) := read.within.seq run
    refine ⟨t,all,header_keep hdr all (by decide),out,new,
      (Frame.saved run 3 (by decide)).trans k,by omega,tail,?_⟩
    exact fun i hi => (r _ hi).trans ((f.mem _ (by simp)).trans (fr _ hi))
  obtain ⟨t,loop,hdr,data,level,_,_,_,fr⟩ := foldList (step G cut) I guard next start
  rw [size] at loop
  exact ⟨t,init.within.seq (set.within.seq (exec_zero.within.seq loop)),data,level,hdr,fr⟩

end GraphAlgorithms.Kruskal

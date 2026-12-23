import Algorithms.Graph.Connectivity.Theory.Kruskal
import Algorithms.Graph.Incidence.Reweight
import Algorithms.Machine.Traversal.Union
import Algorithms.Machine.Algebraic.Select

/-! Process one edge of the Kruskal scan. Register 19 holds the strict
cutoff, and 20 records the last weight that changed the forest. -/
noncomputable section
namespace GraphAlgorithms.Kruskal
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w p : ℕ} {G : Graph n m} {s : D} {x : State n} {cut : ℝ}

def visit : Block :=
  .branch (.test .lt ![19,15])
    (.seq UnionFind.unite (selectField (.test .wordEq ![10,11]) 20 20 15)) .skip

theorem visit_spec (e : Fin m) (h : UnionFind.Table x.sets p w s)
    (lo : s.regs 19 = .inr cut) (level : s.regs 20 = .inr x.level)
    (src : s.regs 10 = .inl (G.src e).val) (dst : s.regs 11 = .inl (G.dst e).val)
    (weight : s.regs 15 = .inr (G.weight e)) :
    ∃ t, ExecWithin w visit s t (UnionFind.unionTime n + 4) ∧
      UnionFind.Table (step G cut x e).sets p w t ∧ t.regs 20 = .inr (step G cut x e).level ∧
      Outside s t p n := by
  have cmp := lt_eval w lo weight
  unfold step
  split
  next yes =>
    obtain ⟨u,run,data,a,b,rest⟩ := UnionFind.unite_spec h _ _ src dst
    have := h.wide
    have eq := wordEq_eval (by omega : (x.sets.rep (G.src e)).val < 2^w)
      (by omega : (x.sets.rep (G.dst e)).val < 2^w) a b
    obtain ⟨t,sel,out,frame⟩ := selectField_spec 20 eq
      ((Frame.saved run 20 (by decide)).trans level) ((Frame.saved run 15 (by decide)).trans weight)
    exact ⟨t,.branch_pos (cmp.trans (by simp [yes])) (run.seq sel.within),
      data.keep (frame.reg 17 (by decide)) (frame.reg 18 (by decide)) frame.mem_eq,
      by simpa only [Fin.val_inj] using out,fun i hi => (frame.mem _ (by simp)).trans (rest i hi)⟩
  next no =>
    exact ⟨s,⟨2,by omega,.branch_neg (n := 0) (cmp.trans (by simp [no])) .skip⟩,h,level,fun _ _ => rfl⟩

def forest (m : ℕ) := COO.width m + m

/-- Only the first permutation returned by tournament sort remains live. -/
structure Header (m : ℕ) (cut : ℝ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl m
  order : s.regs 4 = .inl (COO.width m)
  dst : s.regs 5 = .inl (COO.columns m)
  weight : s.regs 6 = .inl (COO.weights m)
  src : s.regs 7 = .inl 1
  lo : s.regs 19 = .inr cut

abbrev Arrays (G : Graph n m) (s : D) :=
  COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords

def fetch : Block :=
  .seq (.op (.alu .wordSub 3 ![3,1])) <| .seq (loadAt 9 8 4 3) <|
  .seq (loadAt 10 8 7 9) <| .seq (loadAt 11 8 5 9) (loadAt 15 8 6 9)

theorem fetch_spec {k : ℕ} (h : Header m cut s) (arr : Arrays G s)
    (wide : n < 2^w) (room : forest m < 2^w) (lt : k < m)
    (cur : s.regs 3 = .inl (k+1)) (e : Fin m) (edge : s.mem (COO.width m+k) = .inl e.val) :
    ∃ u, Exec w fetch s u 9 ∧ u.regs 3 = .inl k ∧ u.regs 10 = .inl (G.src e).val ∧
      u.regs 11 = .inl (G.dst e).val ∧ u.regs 15 = .inr (G.weight e) := by
  unfold forest COO.width COO.height COO.weights COO.columns at room
  have a : COO.width m+k < 2^w := by unfold COO.width COO.height COO.weights COO.columns; omega
  have b : COO.columns m+e.val < 2^w := by unfold COO.columns; omega
  have c : COO.weights m+e.val < 2^w := by unfold COO.weights COO.columns; omega
  unfold fetch
  exact ⟨_,thenDo 8 (exec_wordSub cur h.one (by omega) (by omega)) <|
    thenDo 6 (exec_loadWordAt (by exact h.order) rfl a (by omega) edge) <|
    thenDo 4 (exec_loadWordAt (by exact h.src) rfl (by omega : 1+e.val < 2^w)
      ((G.src e).isLt.trans wide) (by exact arr.row e)) <|
    thenDo 2 (exec_loadWordAt (by exact h.dst) rfl b ((G.dst e).isLt.trans wide)
      (by exact arr.col e)) (exec_loadFieldAt (by exact h.weight) rfl c (by exact arr.weight e)),
    rfl,rfl,rfl,rfl⟩

end GraphAlgorithms.Kruskal

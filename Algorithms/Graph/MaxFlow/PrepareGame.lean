import Algorithms.Graph.MaxFlow.BuildOperators
import Algorithms.Graph.MaxFlow.Recovery
import Algorithms.Graph.MaxFlow.Transfer
import Algorithms.Graph.FairFlow.BuildProgram

/-! Reuse the initial cut, owner labels and forest produced by balance
preprocessing. Stage the nested register bank in page eight after the
last use of that page for boundary construction. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
open MatrixAlgorithms MatrixAlgorithms.Workspace LevelOrder RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Registers
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {s t : V} {ε : ℝ}
  {T L Y w a b q n z : ℕ} {x : Machine} {S : Finset V}
local notation "R" => Fintype.card E
local notation "D" => Fintype.card (Signed ps)
local notation "Z" => Fintype.card (BoxSimplex.Slot E ps)

def child (a b r d z T L Y : ℕ) :=
  List.ofFn (registers b (Compact.args a r d z
    (RAMLib.BoxSimplex.squarings L (iterations T Y d)) (iterations T Y d)))

private theorem child_spec {r d : ℕ} (h : Workspace.Ready w a x) (fit : Compact.Fit a b r d z)
    (size : 64 < a) (past : 64+32*a ≤ q) (room : q+64 < 2^w)
    (bank : OutputsSlice x.mem q (child a b r d z T L Y)) :
    ∃ y, ExecWithin w (transfer q (base a 8) 64) x y 455 ∧
      Packed a y 8 (child a b r d z T L Y) ∧ Changed a x y 8 := by
  have len : (child a b r d z T L Y).length = 64 := List.length_ofFn
  have := fit.nested
  have ptr : base a 8 = 64+8*a := rfl
  have valid : RAMLib.Algebraic.Record.Valid w (child a b r d z T L Y) := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact register_valid (by omega : 64+32*b < 2^w) (fit.valid h.fit _) i
  let f := Registers.initial (by decide : 7 ≤ 24+64)
  obtain ⟨m,go,out,rest⟩ := RAMLib.Algebraic.copyAt_spec (s := view f x)
    (z := (child a b r d z T L Y).get) (p := base a 8) (q := q)
    (by omega : 1 < 2^w) (by omega) (by omega) (.inr (by omega))
    (fun i => bank _ i.isLt) (fun i => valid _ (List.get_mem ..))
  obtain ⟨y,run,eq,reg⟩ := Registers.invoke (x := x) (by decide : 7 ≤ 24+64) go
  have mem := congrArg Data.mem eq
  rw [len] at run rest
  exact ⟨_,run.within,⟨by omega,fun i hi => (congrFun mem _).trans (out ⟨i,hi⟩)⟩,
    funext (fun i => reg (saved 24 i) (by change 7 ≤ 24+i.val; omega)),
    fun j hj => (congrFun mem _).trans (rest _ (by omega))⟩

private def write (x : Machine) (r : Workspace.Slot) (v : ℕ) :=
  x.set (saved 24 r) (.inl v)

private theorem safe {r : Workspace.Slot} {v : ℕ} (h : Workspace.Ready w a x)
    (lo : 34 ≤ r.val) (fit : v < 2^w) : Workspace.Ready w a (write x r v) := by
  have keep (j : Workspace.Slot) (ne : j ≠ r) : get (write x r v) j = get x j := by
    apply Function.update_of_ne
    intro eq
    have : 24+j.val = 24+r.val := congrArg Fin.val eq
    exact ne (Fin.ext (Nat.add_left_cancel this))
  refine ⟨?_,fun i => (keep (slot i) ?_).trans (h.ptr i),
    (keep 32 (by intro bad; subst r; contradiction)).trans h.zero,
    (keep 33 (by intro bad; subst r; contradiction)).trans h.one,h.fit⟩
  · intro j
    change real.validMove w (get (write x r v) j) = true
    by_cases eq : j = r
    · rw [eq,show get (write x r v) r = .inl v from Function.update_self ..]
      exact decide_eq_true fit
    rw [keep _ eq]
    exact h.valid j
  have : (slot i).val = i.val := rfl
  intro bad
  subst r
  omega

def pointers (b z : ℕ) : Workspace.Program :=
  .seq (.op (.const (saved 24 47) (.word (base b (xp 2))))) <|
  .seq (.op (.const (saved 24 48) (.word (base b (yp 2)))))
    (.op (.const (saved 24 60) (.word z)))

private def updated (b z : ℕ) (x : Machine) :=
  write (write (write x 47 (base b (xp 2))) 48 (base b (yp 2))) 60 z

private theorem pointers_spec {r d : ℕ} (h : Workspace.Ready w a x)
    (fit : Compact.Fit a b r d z) :
    ExecWithin w (pointers b z) x (updated b z x) 3 ∧ Workspace.Ready w a (updated b z x) := by
  have := h.fit
  have := fit.nested
  have size := fit.size
  unfold COO.height at size
  have left : base b (xp 2) < 2^w := by change 64+6*b < 2^w; omega
  have right : base b (yp 2) < 2^w := by change 64+7*b < 2^w; omega
  have count : z < 2^w := by omega
  refine ⟨⟨3,le_rfl,?_⟩,safe (safe (safe h (by decide) left) (by decide) right) (by decide) count⟩
  exact (RAMLib.Algebraic.exec_word left).seq
    ((RAMLib.Algebraic.exec_word right).seq (RAMLib.Algebraic.exec_word count))

def prepare (q a b z : ℕ) : Workspace.Program :=
  .seq (transfer q (base a 8) 64) (.seq (pointers b z) (Entries.buildBoth 60 6 7))

def prepareTime (k r : ℕ) := 455+(3+(56+688*k*r))

open Balance
set_option maxHeartbeats 800000 in
theorem prepare_spec {c : ℝ} (h : Instance G (tests ps) T L (calls L Y) w (stride n) s t (ε/2) x)
    (regs : get x = registers (stride n) (layoutArgs G (tests ps) (layers ps)
      n T L (calls L Y) s (ε/2) c))
    (owners : Packed (stride n) x 1 (ownerCells (tests ps) s (layers ps)))
    (ne : s ≠ t) (fit : Compact.Fit (stride n) b R D Z)
    (size : 64 < stride n) (past : 64+32*stride n ≤ q) (room : q+64 < 2^w)
    (bank : OutputsSlice x.mem q (child (stride n) b R D Z T L Y)) :
    ∃ e, ExecWithin w (.seq start (prepare q (stride n) b Z)) x e
      (startTime G (tests ps) + prepareTime ps.length R) ∧
      Core G ps s t ε T L Y w (stride n) b e ∧
      Stored (stride n) e 17 (COO.flatten (indicator (G.seed (tests ps) s t Finset.univ.toList))) ∧
      get e 44 = get x 44 ∧ ∀ j, 64+32*stride n ≤ j → e.mem j = x.mem j := by
  obtain ⟨d,seed,f,st,_⟩ := start_spec h ne
  obtain ⟨y,copy,packed,k⟩ := child_spec st.ready fit size past room
    (RAMLib.Algebraic.Record.keepSlice bank (fun _ lo _ => f.high _ (past.trans lo)))
  obtain ⟨ptr,ok⟩ := pointers_spec (k.ready st.ready) fit
  let l := updated b Z y
  have below : b ≤ stride n := by have := fit.nested; omega
  have unchanged (j : Workspace.Slot) (hj : j < 47) : get l j = get x j := by
    apply Eq.trans _ ((congrFun k.regs _).trans (f.regs _ (hj.trans (by decide))))
    have aux (i : Workspace.Slot) (hi : 47 ≤ i) (s : Machine) (v : ℕ) :
        get (write s i v) j = get s j := by
      apply Function.update_of_ne
      intro eq
      have : 24+j.val = 24+i.val := congrArg Fin.val eq
      exact (hj.trans_le hi).ne (Fin.ext (Nat.add_left_cancel this))
    exact (aux _ (by decide) _ _).trans ((aux _ (by decide) _ _).trans (aux _ (by decide) _ _))
  have net := k.packed st.net (by decide)
  have lab := k.packed (f.packed owners (by decide)) (by decide)
  have costs := k.vector (f.vector h.costs (by decide)) (by decide)
  have entries : Entries.Ready G ps s w (stride n) 60 l := by
    refine ⟨ok,⟨⟨net.size,net.data⟩,⟨(unchanged _ (by decide)).trans h.edges,?_,?_,?_⟩,h.vsize⟩,
      ?_,rfl,⟨lab.size,lab.data⟩,⟨costs.size,costs.data⟩,fit.size.trans_le below,h.isize⟩
    · exact (congrFun k.regs 56).trans ((f.upper 56 (by decide)).trans (by rw [regs]; rfl))
    · exact (congrFun k.regs 58).trans ((f.upper 58 (by decide)).trans (by rw [regs]; rfl))
    · exact (congrFun k.regs 59).trans ((f.upper 59 (by decide)).trans (by rw [regs]; rfl))
    exact (congrFun k.regs 50).trans ((f.regs 50 (by decide)).trans (by rw [regs]; rfl))
  obtain ⟨e,matrix,left,right,m,g,j⟩ :=
    Entries.buildBoth_spec (i := 6) (j := 7) entries (by decide) (by decide)
  have fr := (g.before le_rfl).thenWrite j (by decide)
  have frame (i : Workspace.Slot) (hi : i < 47) := (congrFun fr.regs i).trans (unchanged i hi)
  have ready := fr.ready ok
  have il : Inputs G (tests ps) T w (stride n) l := by
    have iy := st.toInputs.before (k.before le_rfl) (by decide)
    refine ⟨ok,iy.vertices,iy.edges,iy.tests,iy.zero,iy.one,iy.rateAt,iy.count,entries.edges.graph,
      iy.testsAt.keep (fun p => ⟨p.size,p.data⟩),⟨iy.capacities.size,iy.capacities.data⟩,iy.vsize,iy.isize⟩
  have ky := (h.forest.reserve f.toReserved).update k (by decide)
  have forest : ForestScan.Source G (stride n) l := ⟨ky.raw,ky.limit,ky.top⟩
  have term := k.vector st.pairAt (by decide)
  have cut := k.vector st.cutAt (by decide)
  have extend {i : Page} {r : ℕ} {v : Vec r} (hv : Stored (stride n) y i v)
      (ne : i ≠ 6) (ne' : i ≠ 7) : Stored (stride n) e i v :=
    j.vector (g.vector ⟨hv.size,hv.data⟩ ne) ne'
  refine ⟨_,seed.seq (copy.seq (ptr.seq matrix)),⟨il.before fr (by decide),⟨ready,fit,left,right,
    j.packed (g.packed ⟨packed.size,packed.data⟩ (by decide)) (by decide)⟩,
    (frame _ (by decide)).trans h.half,(frame _ (by decide)).trans h.twice,
    (frame _ (by decide)).trans h.minus,(congrFun fr.regs _).trans rfl,
    (congrFun fr.regs _).trans rfl,(congrFun fr.regs _).trans ?_,
    (congrFun fr.regs _).trans ?_,(congrFun fr.regs _).trans ?_,extend term (by decide) (by decide),
    (forest.update g (by decide)).update j (by decide),st.roomV⟩,extend cut (by decide) (by decide),
    frame _ (by decide),fun i hi => (fr.high _ hi).trans
      (((k.before le_rfl).high i hi).trans (f.high i hi))⟩
  · exact (congrFun k.regs 51).trans ((f.regs 51 (by decide)).trans h.dec)
  · exact (congrFun k.regs 61).trans ((f.upper 61 (by decide)).trans h.limit)
  exact (congrFun k.regs 62).trans ((f.upper 62 (by decide)).trans h.countM)

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search

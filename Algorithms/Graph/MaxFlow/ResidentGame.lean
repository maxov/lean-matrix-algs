import Algorithms.Graph.MaxFlow.CompactQuery
import Algorithms.Graph.MaxFlow.Theory.Deferred
import Algorithms.Graph.FairFlow.LevelOrder

/-! From the requested threshold and resident inputs to both saddle
vectors, leaving the caller's cut, flow and forest untouched. -/
noncomputable section

namespace MatrixAlgorithms.Workspace
variable {a : ℕ} {s t : Machine} {i lo hi : Page} {p : Slot}

theorem PageRange.packed {xs : Cells} (f : PageRange a s t p lo hi)
    (data : Packed a s i xs) (left : lo ≤ i) (right : i < hi) : Packed a t i xs := by
  refine ⟨data.size, RAMLib.Algebraic.Record.keepSlice data.data ?_⟩
  intro j l r
  exact f.mem _ ((base_mono a left).trans l) (r.trans_le
    ((Nat.add_le_add_left data.size.le _).trans (apart a right)))

end MatrixAlgorithms.Workspace

namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Compact
open MatrixAlgorithms MatrixAlgorithms.Workspace LevelOrder RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {ps : List (V → V)} {s t : V} {q : ℝ}
  {a b w T L Y : ℕ} {x d : Machine}
local notation "R" => Fintype.card E
local notation "D" => Fintype.card (Signed ps)
local notation "Z" => Fintype.card (BoxSimplex.Slot E ps)
local notation "N" => iterations T Y D
local notation "P" => RAMLib.BoxSimplex.squarings L N

def bias : Workspace.Program :=
  .seq (duplicate 34 16 20) <| .seq (rescale 34 59 20) (applyOp 36 34 3 20 21 Operator.sparse)

def biasTime (C : I → Finset V) := 36+15*Fintype.card V+4*Balance.rows I+32*testEntries C

theorem bias_spec (h : Balance.Inputs G C T w a x) (atQ : get x 59 = .inr q)
    (term : Stored a x 16 (COO.flatten (Network.pair s t 1)))
    (valid : Reachable G C s t q) :
    ∃ d, ExecWithin w bias x d (biasTime C) ∧
      Stored a d 21 (signedVector (offset G C s t q)) ∧ Before a x d 20 := by
  obtain ⟨m,go,unit,f⟩ := duplicate_spec h.ready h.vertices term 20
  have first := f.before le_rfl
  have g := h.before first (by decide)
  obtain ⟨l,scale,demand,k⟩ := rescale_spec g.ready g.vertices ((congrFun f.regs _).trans atQ) unit
  rw [show q • COO.flatten (Network.pair s t 1) = COO.flatten (Network.pair s t q) by
    funext j; simp [COO.flatten,Network.pair,mul_sub,mul_ite]] at demand
  have prev := first.thenWrite k le_rfl
  have b := h.before prev (by decide)
  obtain ⟨d,prod,out,last⟩ := b.testsAt.forward (k := 21) b.ready b.tests b.vertices
    demand b.isize (by decide) (by decide) (G.balance_readout C _)
  rw [valid.offset_eq]
  refine ⟨_,(go.seq (scale.seq prod)).mono ?_,out,prev.thenWrite last (by decide)⟩
  rw [biasTime,balance_size,Balance.rows]
  omega

theorem Source.before (h : Source G ps T L Y w a b x) (f : Before a x d 20) :
    Source G ps T L Y w a b d :=
  ⟨f.ready h.ready,h.fit,h.first.keep (fun z => f.packed z (by decide)),
    h.second.keep (fun z => f.packed z (by decide)),f.packed h.bank (by decide)⟩

def readback : Workspace.Program := .seq (copyFrom 36 48 20) (copyFrom 35 47 21)

def readTime (r c : ℕ) := 14+7*c+7*r

omit [DecidableEq V] in
theorem readback_spec {p : RAMLib.BoxSimplex.Point E (Signed ps)}
    (ready : Workspace.Ready w a x) (size : 32*b ≤ a) (out : Output ps b x p)
    (rows : get x 35 = .inl R) (cols : get x 36 = .inl D)
    (left : get x 47 = .inl (base b (xp 2))) (right : get x 48 = .inl (base b (yp 2))) :
    ∃ e, ExecWithin w readback x e (readTime R D) ∧
      Stored a e 20 (signedVector p.y) ∧ Stored a e 21 (COO.flatten p.x) ∧ Before a x e 20 := by
  have := ready.fit
  have r : R < b := out.x.size
  have c : D < b := out.y.size
  have xpos : base b (xp 2) = 64+6*b := rfl
  have ypos : base b (yp 2) = 64+7*b := rfl
  have safe : base b (xp 2)+R ≤ base a 20 := by rw [xpos]; change _ ≤ 64+20*a; omega
  obtain ⟨m,dual,y,f⟩ := copyFrom_spec (j := 20) ready cols right out.y.data
    (by omega) (by omega) (.inl (by rw [ypos]; change _ ≤ 64+20*a; omega))
  obtain ⟨e,primal,x',g⟩ := copyFrom_spec (j := 21) (x := COO.flatten p.x) (f.ready ready)
    ((congrFun f.regs _).trans rows) ((congrFun f.regs _).trans left)
    (fun i => (f.mem _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le safe))).trans (out.x.data i))
    (by omega) (by omega) (.inl (safe.trans (base_mono _ (by decide))))
  exact ⟨_,(dual.seq primal).mono (by unfold readTime; omega),g.vector y (by decide),x',
    (f.before le_rfl).thenWrite g (by decide)⟩

def game : Workspace.Program := .seq bias (.seq run readback)

def gameBill (C : I → Finset V) (r d n : ℕ) := biasTime C + (n+readTime r d)

theorem Source.game_spec (h : Source G ps T L Y w a b x)
    (core : Balance.Inputs G (tests ps) T w a x)
    (term : Stored a x 16 (COO.flatten (Network.pair s t 1)))
    (left : get x 47 = .inl (base b (xp 2))) (right : get x 48 = .inl (base b (yp 2)))
    (atQ : get x 59 = .inr q) (valid : Reachable G (tests ps) s t q) :
    let p := acceleratedQuery G (tests ps) s t T L Y q
    ∃ e, Clock.Checked w game x e (gameBill (tests ps) R D (timeBound R D Z P N))
      (gameBill (tests ps) R D (spaceBound R D Z P b)) ∧
      Stored a e 20 (signedVector p.2) ∧ Stored a e 21 (COO.flatten p.1) ∧
      get e = get x ∧ PageRange a x e 0 1 20 := by
  obtain ⟨m,start,off,f⟩ := bias_spec core atQ term valid
  obtain ⟨l,go,out,regs,mem⟩ := (h.before f).solve off
  have reg := regs.trans f.regs
  obtain ⟨e,post,y,p,g⟩ := readback_spec (h.ready.keep reg) h.fit.nested out
    ((congrFun reg _).trans core.edges) ((congrFun reg _).trans core.tests)
    ((congrFun reg _).trans left) ((congrFun reg _).trans right)
  have eq := g.regs.trans reg
  refine ⟨_,(go.appendWithin post).prepend start,y,p,eq,fun i _ => congrFun eq i,
    fun i lo hi => (g.mem i hi).trans ((mem i lo).trans (f.mem i hi)),?_⟩
  intro i hi
  exact (g.high i hi).trans ((mem i ((show base a 1 ≤ 64+32*a by simp [base]; omega).trans
    hi)).trans (f.high i hi))

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Compact

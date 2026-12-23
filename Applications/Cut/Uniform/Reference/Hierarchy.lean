import Applications.Cut.Uniform.Rounding.Preprocess
import Applications.Cut.Uniform.Reference.BranchBudget
import Applications.Cut.Uniform.Reference.Play

/-! A single online execution from the original weighted graph to the
first checked solver request. The fallback, original graph and clipped capacities are
still live when the program returns the selected index. -/
noncomputable section
namespace UniformCut.RAM.Hierarchy
open GraphAlgorithms MatrixAlgorithms Sides RAMLib RAMLib.Online RAMLib.Online.Flat Cslib
open GraphAlgorithms.Congestion.Network (signSource inputWidth inputSource start25)
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m
local notation "Net" => Congestion.Network (Fin n) (Fin m)

def base (H : Net) :=
  max (bufferEnd H) (max H.reserved (COO.width m + Kruskal.space n m))

def stage (q : ℕ) : MatrixAlgorithms.Block :=
  .seq (.op (.const 21 (.word q))) preprocessAt

/-- Start from the original encoding. The scale and the certificate are
independent of the width and the address chosen for the saved graph. -/
theorem stage_spec (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected es G.src G.dst) (density : m ≤ n^2) :
    ∃ (t : ℝ) (F : Side ℝ vs) (cert : Clipping.Certificate vs es G.src G.dst G.weight t F),
      ∀ {q w : ℕ}, COO.width m + Kruskal.space n m ≤ q → savedEnd q n m < 2^w →
        GenericRAM.Algebraic.InputFits w G.network.rawCells ∧
        ∃ a, GenericRAM.ExecWithin w (stage q) (initial G.network.rawCells) a
          (1+preprocessTime n m) ∧ Prepared G q cert a := by
  obtain ⟨t,F,cert,call⟩ := preprocessAt_spec G hn edges pos conn density
  refine ⟨t,F,cert,?_⟩
  intro q w safe room
  have init := RAMLib.Algebraic.exec_word (s := initial G.network.rawCells) (dst := 21)
    (by unfold savedEnd at room; omega : q < 2^w)
  obtain ⟨a,prep,data,_⟩ := call (s := (initial G.network.rawCells).set 21 (.inl q))
    rfl rfl (initial_slice _) safe room
  refine ⟨Edges.graph_fits G.network.indexed ?_ ?_,a,init.within.seq prep,data⟩ <;>
    rw [Fintype.card_fin] <;> unfold savedEnd at room <;> omega

def finishAt (H : Net) (q : ℕ) : CPU 25 := .seq (pack H q)
  (.seq (Numerical.Board.prepare (Fintype.card (Fin n)) (Fintype.card (Fin m)) (H.autoBits+1) q)
    (Numerical.Board.submit (Fintype.card (Fin n)) (Fintype.card (Fin m)) (H.autoBits+1) q))

def finish (H : Net) := finishAt H (base H)

def code (H : Net) := H.throughHierarchy (stage (base H)) (finish H)

def withTurn (H : Net) :=
  (code H).seq (Numerical.Board.turn (Fintype.card (Fin n)) (Fintype.card (Fin m))
    (H.autoBits+1) (base H))

def algorithm (H : Net) :=
  (code H).seq (Numerical.Board.play (Fintype.card (Fin n)) (Fintype.card (Fin m))
    (H.autoBits+1) (base H))

def programSize (H : Net) := max (withTurn H).size (algorithm H).size

def finishTime (n m k : ℕ) := setupTime n m k + (Assembly.time n m+4+(21*m+38*n+85))

def storage (H : Net) :=
  max (savedEnd (base H) n m)
    (Numerical.Board.reserve (Fintype.card (Fin n)) (Fintype.card (Fin m)) (H.autoBits+1) (base H))

def width (H : Net) :=
  max (inputWidth H.autoBits (Fintype.card (Fin n)) (Fintype.card (Fin m)))
    (max (ticketWidth (Fintype.card (Fin n)))
      ((max (max (storage H) (H.autoBits+1+1)) (programSize H)).log2+1))

theorem width_spec (H : Net) :
    storage H < 2^width H ∧ H.autoBits+1+1 < 2^width H ∧
      (withTurn H).size < 2^width H ∧ (algorithm H).size < 2^width H := by
  have fit : max (max (storage H) (H.autoBits+1+1)) (programSize H) < 2^width H :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
      ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨space,program⟩ := max_lt_iff.mp fit
  exact ⟨(max_lt_iff.mp space).1,(max_lt_iff.mp space).2,max_lt_iff.mp program⟩

def source (H : Net) : Source :=
  signSource (width H) ((inputSource H.autoBits (Fintype.card (Fin n)) (Fintype.card (Fin m))).fits.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left ..)))

def deadline (H : Net) := 1 + preprocessTime n m + H.approximatorTime +
    finishTime (Fintype.card (Fin n)) (Fintype.card (Fin m)) (H.autoBits+1)

def run (H : Net) : ProbComp (Trace (Exit 25)) :=
  Online.run (step (source H) ((code H).program 8)) (deadline H) (0,start25 G.network.rawCells)

variable {t : ℝ} {F : Side ℝ (List.finRange n)} (cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F)

variable (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected (List.finRange m) G.src G.dst)

abbrev Phase := ∀ {n m k q : ℕ}, ℕ → ℕ → Exit 25 → Numerical.Board n m (Fin q) (Fin k) → Prop

def ResultAt (q w : ℕ) (y : Exit 25) (loss : ℝ) (post : Phase := @Numerical.Board.Loaded) :=
  let H := Work.roundedNetwork G.src G.dst cert
  ∃ ps : List (Fin n → Fin n), ps.length = H.autoBits+1 ∧
    H.Approximates ps (Congestion.Network.qualityBound H.autoBits
      (Congestion.Network.confidence H.autoBits H.autoBits)) ∧
    NumericalLayout G edges hn conn cert ps loss (post q w y)

def Result (y : Exit 25) (loss : ℝ) (post : Phase := @Numerical.Board.Loaded) :=
  let H := Work.roundedNetwork G.src G.dst cert
  ResultAt G cert edges hn conn (base H) (width H) y loss post

def Output (y : Exit 25) (post : Phase := @Numerical.Board.Loaded) :=
  ∃ loss, Result G cert edges hn conn y loss post ∧ loss ≤ 3*((n:ℝ)^5)⁻¹

theorem saved_of_prepared {q : ℕ} {a : D} {mem : ℕ → ℕ ⊕ ℝ} (h : Prepared G q cert a)
    (keep : ∀ j, q ≤ j → j < savedEnd q n m → mem j = a.mem j) : Saved G q t F mem := by
  unfold savedEnd at keep
  have nv := Fintype.card_fin n
  have ne := Fintype.card_fin m
  refine ⟨fun i => (keep _ (by omega) (by omega)).trans (h.fallback i),?_,
    fun i => (keep _ (by omega) (by omega)).trans (h.clipped i)⟩
  intro i hi
  rw [Congestion.Network.rawCells_length,Fintype.card_fin] at hi
  exact (keep _ (by omega) (by omega)).trans (h.original i (by
    rwa [Congestion.Network.rawCells_length,Fintype.card_fin]))

theorem finishAt_spec {q w : ℕ} {a : D} {z : Data 25}
    (pos : ∀ e, 0 < G.weight e) (data : Prepared G q cert a) :
    let H := Work.roundedNetwork G.src G.dst cert
    let N := Fintype.card (Fin n)
    let M := Fintype.card (Fin m)
    bufferEnd H ≤ q → H.reserved ≤ q → savedEnd q n m < 2^w →
    H.autoBits+1+1 < 2^w → ticketWidth N ≤ w →
    Numerical.Board.reserve N M (H.autoBits+1) q < 2^w →
    H.ApproxOutput (z.regs 6,z) → (∀ i, H.reserved ≤ i → z.mem i = a.mem i) →
    ∃ u, GenericRAM.ExecWithin w (finishAt H q) z u (finishTime N M (H.autoBits+1)) ∧
      GenericRAM.Algebraic.real.validMove w (u.regs 8) = true ∧
      ∃ loss, ResultAt G cert edges hn conn q w (u.regs 8,u) loss ∧ loss ≤ 3*((n:ℝ)^5)⁻¹ := by
  dsimp only
  intro free keep room levels wide priceRoom ok mem
  let H := Work.roundedNetwork G.src G.dst cert
  have saved := saved_of_prepared G cert data (mem := z.mem) (fun i hi _ => mem i (keep.trans hi))
  have price : SparseTests.Pricing.upper (Fintype.card (Fin n)) (Fintype.card (Fin m))
      (H.autoBits+1) (q+n+COO.width m) < 2^w := by
    have board := Numerical.Board.rate_room priceRoom
    unfold Numerical.Board.rateBase at board
    simp only [Fintype.card_fin] at board ⊢
    unfold H
    omega
  obtain ⟨u,go,valid,⟨ps,out⟩,rest⟩ := pack_spec G H (t := t) hn ok saved.original saved.clipped
    free (w := w) room price levels
  have stored := saved_of_prepared G cert data (mem := u.mem)
    (fun i hi lt => (rest i hi lt).trans (mem i (keep.trans hi)))
  obtain ⟨loss,lay,bound⟩ := numerical_layout G edges hn conn pos cert ps out.1 out.2.1
  obtain ⟨⟨v,d⟩,last,key,ret,res⟩ := loaded out free
    wide priceRoom
    (live lay out stored)
  change v = d.regs 8 at ret
  subst v
  change d.regs 8 = u.regs 8 at key
  exact ⟨d,go.seq last,key.symm ▸ valid,loss,⟨ps,out.1,out.2.1,res⟩,bound⟩

def Contract :=
  let H := Work.roundedNetwork G.src G.dst cert
  let src := source H
  let z := run G H
  GenericRAM.Algebraic.InputFits src.width G.network.rawCells ∧
  Online.Workspace src ((code H).program 8) (0,start25 G.network.rawCells) (deadline H) (deadline H+9) ∧
  OracleComp.QueriesSatisfy (· = 1) z ∧
  (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤
    Congestion.Network.signCount H.autoBits (Fintype.card (Fin n)) ∧
  z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (Output G cert edges hn conn y))) ≤ 1/2^H.autoBits

theorem build (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected es G.src G.dst) (density : m ≤ n^2) :
    ∃ (t : ℝ) (F : Side ℝ vs) (cert : Clipping.Certificate vs es G.src G.dst G.weight t F),
      Contract G cert edges hn conn := by
  obtain ⟨t,F,cert,call⟩ := stage_spec G hn edges pos conn density
  let H := Work.roundedNetwork G.src G.dst cert
  let q := base H
  let w := width H
  obtain ⟨space,levels,turn,_⟩ := width_spec H
  have fit : (code H).size < 2^w := lt_of_le_of_lt (Nat.le_add_right ..) turn
  obtain ⟨room,priceRoom⟩ := max_lt_iff.mp space
  change savedEnd q n m < 2^w at room
  have safe : COO.width m + Kruskal.space n m ≤ q := (le_max_right ..).trans (le_max_right ..)
  have keep : H.reserved ≤ q := (le_max_left ..).trans (le_max_right ..)
  have endAt : H.approximatorLimit < 2^w := by
    have := H.limit_le_reserved
    unfold savedEnd at room
    omega
  obtain ⟨fits,a,ready,data⟩ := call safe room
  have wide : 2^1 < 2^w := (source H).fits
  have pipe := H.throughHierarchy_spec (wide := wide) (xs := G.network.rawCells)
    (T := finishTime (Fintype.card (Fin n)) (Fintype.card (Fin m)) (H.autoBits+1))
    ready data.zero data.rounded (finish H) 8 (Output G cert edges hn conn) (le_max_left ..) endAt fit (by
      intro z ok mem
      exact finishAt_spec G cert edges hn conn pos data (le_max_left ..) keep room levels
        ((le_max_left ..).trans (le_max_right ..)) priceRoom ok mem)
  exact ⟨t,F,cert,fits,pipe⟩

end UniformCut.RAM.Hierarchy

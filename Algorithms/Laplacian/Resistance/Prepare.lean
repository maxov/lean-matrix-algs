import Algorithms.Graph.Incidence.Unit
import Algorithms.Laplacian.Resistance.Theory.Units
import Algorithms.Numerics.Approximation.RelativeMap
import Computation.RAM.AccessFrame

/-!
# Prepare a weighted graph for a resistance sketch

The input is a graph followed by a positive field tolerance. The output keeps
the edge order and contains the normalized graph, the original weight unit and
one approximate square root per edge. The ratio bound used in the cost proof
is never supplied to the program.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic RAMLib.Approximation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w : ℕ} {G : Graph n m} {ε W : ℝ} {s : D}

def preparedEnc := encProd Edges.unitEnc vectorEnc

def prepared (G : Graph n m) (ε : ℝ) : (Edges.Input × ℝ) × List ℝ :=
  ((⟨n,m,G.inUnits⟩,G.unitWeight), List.ofFn (coefficients G ε))

theorem graph_length (G : Graph n m) :
    (Edges.graphEnc.encode ⟨n,m,G⟩).length = COO.width m := by
  change (G.cells ++ [Sum.inl (β := ℝ) n]).length = _
  rw [List.length_append, Graph.cells, COO.triples_length]
  rfl

theorem unit_length (G : Graph n m) (ε : ℝ) :
    (Edges.unitEnc.encode (⟨n,m,G⟩,ε)).length = COO.width m + 1 := by
  change (Edges.graphEnc.encode ⟨n,m,G⟩ ++ [Sum.inr (α := ℕ) ε]).length = _
  rw [List.length_append, graph_length]
  rfl

theorem prepared_length (G : Graph n m) (ε : ℝ) :
    (preparedEnc.encode (prepared G ε)).length = COO.width m + 2 + m := by
  change (Edges.unitEnc.encode (⟨n,m,G.inUnits⟩,G.unitWeight) ++
    vectorEnc.encode (List.ofFn (coefficients G ε))).length = _
  rw [List.length_append, unit_length, vector_length]
  omega

private def readTolerance : Block := .seq COO.locate (.op (.load 23 12))

private theorem readTolerance_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (Edges.unitEnc.encode (⟨n,m,G⟩,ε)))
    (room : COO.width m < 2^w) :
    ∃ t, Exec w readTolerance s t 11 ∧ t.regs 0 = .inl 0 ∧ t.regs 23 = .inr ε ∧
      OutputsSlice t.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩) := by
  obtain ⟨graph,last⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G⟩)
    (r := [Sum.inr (α := ℕ) ε]) stored
  rw [graph_length, zero_add, outputsSlice_cons] at last
  obtain ⟨triples,_⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) graph
  obtain ⟨len,_⟩ := COO.unpack_arrays (A := G.coords) triples
  obtain ⟨d,run,located,mem⟩ := COO.locate_spec zero len room
  have load := exec_read (dst := 23) located.w ((congrFun mem _).trans last.1) room rfl
  exact ⟨_,run.seq load,located.zero,rfl,show OutputsSlice d.mem _ _ from mem.symm ▸ graph⟩

private def position : Block :=
  .seq (.op (.copy 11 2)) <| .seq (.op (.copy 12 1)) <| .seq (.op (.copy 13 6)) <|
  .seq (.op (.alu .wordAdd 14 ![14,1])) <| .seq (.op (.const 15 (.rational (1/8))))
    (.op (.alu .mul 15 ![23,15]))

private theorem position_spec (h : Edges.Normalized G s) (tol : s.regs 23 = .inr ε)
    (fit : COO.width m < 2^w) :
    ∃ t, Exec w position s t 6 ∧ Root.MapInput m (COO.weights m) (COO.width m) (ε/8) t ∧
      t.mem = s.mem := by
  unfold COO.width COO.height at fit
  refine ⟨_, thenDo 5 (exec_copy h.len (by omega)) <|
    thenDo 4 (exec_copy (n := 1) (by exact h.one) (by omega)) <|
    thenDo 3 (exec_copy (n := COO.weights m) (by exact h.base) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := COO.height m) (v := 1) (by exact h.height) (by exact h.one) fit) <|
    thenDo 1 (exec_rational w (1/8))
      (exec_mul (x := ε) (y := ((1/8 : ℚ) : ℝ)) (by exact tol) rfl), ⟨rfl,rfl,rfl,rfl,?_⟩,rfl⟩
  change Sum.inr (α := ℕ) (ε * ((1/8 : ℚ) : ℝ)) = .inr (ε / 8)
  norm_num [div_eq_mul_inv]

private def header : Block :=
  .seq (storeAt 11 14 14 12) (.op (.alu .wordAdd 14 ![14,12]))

private theorem header_spec {p q : ℕ} {δ : ℝ} (a : Root.MapInput m p q δ s)
    (len : m < 2^w) (room : q+2 < 2^w) :
    ∃ t, Exec w header s t 3 ∧ Writes w header s (q+1) 1 ∧
      Root.MapInput m p (q+2) δ t ∧ t.mem (q+1) = .inl m ∧
      ∀ i ≠ q+1, t.mem i = s.mem i := by
  have store := exec_storeWordAt (tmp := 14) a.target a.one (by omega : q+1 < 2^w)
    (by decide : (11 : Reg) ≠ 14) a.length len
  let t := (s.set 14 (.inl (q+1))).write (q+1) (.inl m)
  have inc := exec_wordAdd (x := t) (dst := 14) (a := 14) (b := 12) (u := q+1) (v := 1)
    rfl a.one room
  exact ⟨_,store.seq inc,AtOps.seq store.within
    (writesAt a.target a.one (by omega) (by simp)) (WritesIn.read rfl),
    ⟨a.length,a.one,a.source,rfl,a.tolerance⟩,Function.update_self ..,
    fun _ ne => Function.update_of_ne ne _ _⟩

def prepare : Block :=
  .seq readTolerance <| .seq Edges.normalizeWeights <| .seq position <|
    .seq header <| .seq Root.relativeMap (.op (.const 0 (.word 0)))

def prepareBits (W ε : ℝ) := Nat.clog 2 ⌈32*W/ε⌉₊

def prepareCost (m : ℕ) (W ε : ℝ) := m * (13 * prepareBits W ε + 63) + 51

/-- The prefix may be followed by other live data. No initialization of
the extra space used by the coefficient vector is required. -/
theorem prepare_spec (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (Edges.unitEnc.encode (⟨n,m,G⟩,ε)))
    (hn : n < 2^w) (room : COO.width m+2+m < 2^w)
    (precision : prepareBits W ε + 1 < 2^w) :
    ∃ t, ExecWithin w prepare s t (prepareCost m W ε) ∧
      slice 0 preparedEnc w (prepared G ε) t ∧ t.regs 0 = .inl 0 ∧
      Writes w prepare s (COO.weights m) (2*m+3) ∧ Outside s t (COO.weights m) (2*m+3) := by
  obtain ⟨d,read,z,tol,graph⟩ := readTolerance_spec zero stored (by omega : COO.width m < 2^w)
  obtain ⟨u,scale,⟨p,addr,_,_,unit,valid⟩,_,changed,h⟩ :=
    Edges.normalizeWeights_state G z graph hn (by omega)
  rw [h.zero, Sum.inl.injEq] at addr
  subst p
  obtain ⟨v,setup,a,mem⟩ := position_spec h ((Frame.saved scale 23 (by decide)).trans tol)
    (by omega : COO.width m < 2^w)
  have len : m < 2^w := by unfold COO.width COO.height at room; omega
  obtain ⟨b,write,headWrite,ready,head,rest⟩ := header_spec a len (by omega)
  have cells : Holds b (COO.weights m) G.inUnits.weight := fun j =>
    (rest _ (by unfold COO.width COO.height; omega)).trans
      ((congrFun mem _).trans (h.values j))
  obtain ⟨t,roots,rootWrite,_,out,keep⟩ := Root.relativeMap_spec ready cells
    G.inUnits.nonneg (coefficient_bits he ratio) precision len
    (by unfold COO.width COO.height at room; omega) room.le
    (.inr (by unfold COO.width COO.height; omega))
  have clear := exec_word (s := t) (dst := 0) (Nat.two_pow_pos w)
  have run : ExecWithin w prepare s (t.set 0 (.inl 0)) (prepareCost m W ε) := by
    refine (read.within.seq (scale.seq (setup.within.seq
      (write.within.seq (roots.seq clear.within))))).mono (le_of_eq ?_)
    unfold prepareCost Root.mapCost prepareBits
    ring
  have writes : Writes w prepare s (COO.weights m) (2*m+3) := by
    refine AtOps.seq read.within (WritesIn.read (by decide)) <|
      AtOps.seq scale (WritesIn.mono changed ?_) <|
      AtOps.seq setup.within (WritesIn.read (by decide)) <|
      AtOps.seq write.within (WritesIn.mono headWrite ?_) <|
      AtOps.seq roots (WritesIn.mono rootWrite ?_) (WritesIn.read rfl)
    all_goals
      intro i hi
      simp only [Set.mem_Ico, COO.width, COO.height] at hi ⊢
      omega
  refine ⟨_,run,⟨0,rfl,Nat.two_pow_pos _,?_,?_,?_⟩,rfl,writes,
    fun i hi => (WritesIn.frame writes run).2 i (by simp only [Set.mem_Ico]; omega)⟩
  · rw [prepared_length, zero_add]
    exact room.le
  · change OutputsSlice t.mem 0 (Edges.unitEnc.encode (⟨n,m,G.inUnits⟩,G.unitWeight) ++
      vectorEnc.encode (List.ofFn (coefficients G ε)))
    apply joinSlices
    · apply Record.keepSlice unit
      intro i _ hi
      rw [unit_length,zero_add] at hi
      exact (keep i (.inl (by omega))).trans ((rest i hi.ne).trans (congrFun mem _))
    rw [unit_length,zero_add,vector_slice]
    exact ⟨(keep _ (.inl (by omega))).trans head,out⟩
  · intro x hx
    change x ∈ Edges.unitEnc.encode (⟨n,m,G.inUnits⟩,G.unitWeight) ++
      vectorEnc.encode (List.ofFn (coefficients G ε)) at hx
    rcases List.mem_append.mp hx with h|h
    · exact valid x h
    rw [vector_cells,List.mem_cons,List.mem_ofFn] at h
    rcases h with rfl|⟨e,rfl⟩
    · exact decide_eq_true len
    rfl

/-- Uniform invocation from the ordinary initialized state, including the halt.
The entire input and every store fit in the 4m+6 cells of the result. -/
theorem prepare_run (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (hw : Cslib.WordRAM.logWidth 8 (n+m+prepareBits W ε) ≤ w) :
    let input := Edges.unitEnc.encode (⟨n,m,G⟩,ε)
    InputFits w input ∧
    WritesIn w prepare (initial input) (Set.Iio (4*m+6)) ∧
    ∃ k, ExecutesSlice w (prepare.program 0) ⟨0,initial input⟩ (preparedEnc.encode (prepared G ε)) k ∧
      k ≤ prepareCost m W ε + 1 := by
  obtain ⟨wide,cap⟩ := space_of_width hw
  have room : COO.width m + 2 + m < 2^w := by
    unfold COO.width COO.height COO.weights COO.columns
    omega
  obtain ⟨_,⟨k,hk,run⟩,result,_,writes,_⟩ := prepare_spec he ratio
    (s := initial (Edges.unitEnc.encode (⟨n,m,G⟩,ε))) rfl (initial_slice _) (by omega) room (by omega)
  have pc : prepare.size < 2^8 := by decide
  refine ⟨⟨?_,?_⟩,WritesIn.mono writes ?_,_,result.halt run
    (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)),Nat.add_le_add_right hk _⟩
  · rw [unit_length]
    omega
  · intro x hx
    change x ∈ Edges.graphEnc.encode ⟨n,m,G⟩ ++ [Sum.inr (α := ℕ) ε] at hx
    rcases List.mem_append.mp hx with h|h
    · exact (Edges.graph_fits G (by omega : n < 2^w) (by omega)).2 x h
    obtain rfl := List.mem_singleton.mp h
    rfl
  intro i hi
  simp only [Set.mem_Ico, Set.mem_Iio, COO.weights, COO.columns] at hi ⊢
  omega

end GraphAlgorithms.Graph.Resistance

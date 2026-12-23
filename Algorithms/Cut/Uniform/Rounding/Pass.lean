import Algorithms.Cut.Uniform.Rounding.Capacity
import Algorithms.Graph.Incidence.Reweight
import Algorithms.Machine.Algebraic.MapPair

/-! Given the bottleneck threshold, compute both endpoints and scan
the graph once. The rounded graph stays at zero. A caller-selected
array holds the clipped capacities in the same edge order. -/
noncomputable section
namespace UniformCut.RAM.Capacity
open GraphAlgorithms MatrixAlgorithms MatrixAlgorithms.Kernel Sides
open RAMLib RAMLib.Algebraic RAMLib.Algebraic.IntegerSearch Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
  {u : E → ℝ} {t : ℝ} {F : Side ℝ vs} {n m q w : ℕ} {s : D}

def endpoints : Block :=
  .seq (.op (.alu .toField 17 ![17])) <| .seq (.op (.alu .toField 5 ![2])) <|
  .seq (.op (.alu .mul 4 ![17,17])) <| .seq (.op (.alu .mul 4 ![4,4])) <|
  .seq (.op (.alu .mul 4 ![4,17])) <| .seq (.op (.alu .div 4 ![20,4])) <|
  .seq (.op (.alu .add 5 ![5,5])) <| .seq (.op (.alu .mul 5 ![5,17]))
    (.op (.alu .mul 5 ![5,20]))

theorem endpoints_spec (pos : 0 < n) (hn : n < 2^w) (hm : m < 2^w)
    (vertices : s.regs 17 = .inl n) (edges : s.regs 2 = .inl m) (threshold : s.regs 20 = .inr t) :
    ∃ d, Exec w endpoints s d 9 ∧ d.regs 4 = .inr (t*((n:ℝ)^5)⁻¹) ∧
      d.regs 5 = .inr (2*(m:ℝ)*n*t) := by
  let a := (n:ℝ)
  let b := (m:ℝ)
  have nz : a*a*(a*a)*a ≠ 0 := by unfold a; positivity
  rw [show (n:ℝ)^5 = a*a*(a*a)*a by unfold a; ring,← div_eq_mul_inv,two_mul]
  unfold endpoints
  exact ⟨_,thenDo 8 (exec_toField vertices hn) <|
    thenDo 7 (exec_toField (by exact edges) hm) <|
    thenDo 6 (exec_mul (x := a) (y := a) rfl rfl) <|
    thenDo 5 (exec_mul (x := a*a) (y := a*a) rfl rfl) <|
    thenDo 4 (exec_mul (x := a*a*(a*a)) (y := a) rfl rfl) <|
    thenDo 3 (exec_div (x := t) (by exact threshold) rfl nz) <|
    thenDo 2 (exec_add (x := b) (y := b) rfl rfl) <|
    thenDo 1 (exec_mul (x := b+b) (y := a) rfl rfl)
      (exec_mul (x := (b+b)*a) (y := t) rfl (by exact threshold)),rfl,rfl⟩

def slots : Fin 7 ↪ Reg :=
  ⟨fun i => ⟨10+i.val,by omega⟩,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def layout : MapPair 24 :=
  ⟨⟨3,2,1,6,13,8,by decide,by decide⟩,21,9,by decide,by decide⟩

def pass : Block :=
  .seq Edges.locateGraph (.seq endpoints (layout.program (quantize slots 9 4 5)))

def time (n m : ℕ) := 23 + m * (25+11*(1+8*Work.bits n))

private def keep (j : Reg) : Prop := j ≠ 3 ∧ (j.val < 8 ∨ 17 ≤ j.val)

private instance (j : Reg) : Decidable (keep j) := by unfold keep; infer_instance

/-- The edge indexing is explicit so that callers can use either the
original order or a finite network's canonical enumeration. -/
theorem pass_spec {G H : GraphAlgorithms.Graph n m}
    (cert : Clipping.Certificate vs es src dst u t F) (order : Fin m → E)
    (nv : vs.length = n) (ne : es.length = m) (pos : 0 < n)
    (input : G.weight = u ∘ order) (source : G.src = H.src) (target : G.dst = H.dst)
    (output : H.weight = (Work.roundedNetwork src dst cert).cap ∘ order)
    (zero : s.regs 0 = .inl 0) (threshold : s.regs 20 = .inr t) (ptr : s.regs 21 = .inl q)
    (stored : OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩))
    (hn : n < 2^w) (room : COO.width m < 2^w) (after : COO.width m ≤ q) (space : q+m ≤ 2^w) :
    ∃ d, ExecWithin w pass s d (time n m) ∧
      OutputsSlice d.mem 0 (Edges.graphEnc.encode ⟨n,m,H⟩) ∧
      Holds d q (Clipping.clip vs es t u ∘ order) ∧ d.regs 0 = .inl 0 ∧
      d.regs 21 = .inl q ∧ ∀ i, (i < COO.weights m ∨ COO.height m ≤ i) →
        (i < q ∨ q+m ≤ i) → d.mem i = s.mem i := by
  obtain ⟨a,loc,h,num,weights,mem⟩ := Edges.locateGraph_spec zero stored hn room
  have fit := room
  unfold COO.width COO.height at fit after
  have hm : m < 2^w := by omega
  have tr := (Frame.saved loc.within 20 (by decide)).trans threshold
  obtain ⟨d,prep,low,high⟩ := endpoints_spec pos hn hm num h.len tr
  have frame := Frame.scratch prep.within {4,5,17} (by decide)
  have base : d.regs 21 = .inl q :=
    (frame.reg 21 (by decide)).trans ((Frame.saved loc.within 21 (by decide)).trans ptr)
  have data : Holds d (COO.weights m) G.weight :=
    fun i => (frame.mem _ (by simp)).trans (weights i)
  have lo : d.regs 4 = .inr (Clipping.floor vs t) := by
    simpa only [Clipping.floor,count,RealCut.count_list,nv] using low
  have hi : d.regs 5 = .inr (Clipping.ceiling vs es t) := by
    simpa only [Clipping.ceiling,count,RealCut.count_list,nv,ne] using high
  obtain ⟨e,run,out,clip,regs,rest⟩ := layout.spec keep
    (f := quantize slots 9 4 5) (y := H.weight) (z := Clipping.clip vs es t u ∘ order)
    (b := 16+11*(1+8*Work.bits vs.length)) (by decide) (by decide)
    ((frame.reg 1 (by decide)).trans h.one) ((frame.reg 2 (by decide)).trans h.len)
    ((frame.reg 6 (by decide)).trans h.val) base hm (by omega) space (.inl (by omega)) data
    (by
      intro j x arg same
      rw [input] at arg
      obtain ⟨y,r,c,v,fr⟩ := capacity_call (slots := slots) (arg := 9) (low := 4) (high := 5)
        w cert (order j) arg ((same 4 (by decide)).trans lo) ((same 5 (by decide)).trans hi)
        (by decide) (by decide) (by decide)
      rw [output]
      refine ⟨y,r,v,c,?_,funext fun i => fr.mem i (by simp)⟩
      exact fun i h => fr.reg i (by revert i; decide))
  have unchanged (i) (h₁ : i < COO.weights m ∨ COO.height m ≤ i) (h₂ : i < q ∨ q+m ≤ i) :=
    (rest i h₁ h₂).trans ((frame.mem i (by simp)).trans (congrFun mem i))
  refine ⟨e,(loc.within.seq (prep.within.seq run)).mono ?_,
    Edges.replace_weights stored source target out
      (fun i hi => unchanged i (.inl hi) (.inl (by omega)))
      (unchanged _ (.inr le_rfl) (.inl (by unfold COO.height; omega))),clip,
    (regs 0 (by decide)).trans ((frame.reg 0 (by decide)).trans h.zero),
    (regs 21 (by decide)).trans base,unchanged⟩
  rw [nv,time]
  exact le_of_eq (by ring)

end UniformCut.RAM.Capacity

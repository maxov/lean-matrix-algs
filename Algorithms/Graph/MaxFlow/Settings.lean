import Algorithms.Graph.MaxFlow.Precision
import Computation.Algebraic.Literal

/-!
# Runtime solver settings

Use field arithmetic throughout. Large iteration counts never serve as
indices, and their representation requires no conversion to words.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Setup
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance
variable {w b r Y : ℕ} {s : Machine} {ε : ℝ}

def scales (b : ℕ) : Workspace.Program :=
  .seq (.op (.const 6 (.rational (b+4 : ℕ)))) <|
  .seq (.op (.alu .add 6 ![6,5])) <| .seq (.op (.const 7 (.rational 6))) <|
  .seq (.op (.alu .mul 6 ![7,6])) <| .seq (.op (.const 8 (.rational 4))) <|
  .seq (.op (.alu .mul 9 ![8,6])) <| .seq (.op (.alu .add 9 ![9,7])) <|
  .seq (.op (.alu .mul 9 ![9,4])) <| .seq (.op (.const 10 (.rational (6*(2^56*b^7) : ℕ))))
  (.op (.alu .mul 10 ![10,9]))

private structure Scales (b Y : ℕ) (ε : ℝ) (s : Machine) : Prop where
  input : s.regs 1 = .inr ε
  one : s.regs 2 = .inr 1
  steps : s.regs 6 = .inr (stages b Y : ℝ)
  four : s.regs 8 = .inr 4
  denominator : s.regs 9 = .inr (precision b Y : ℝ)
  scale : s.regs 10 = .inr (lengthScale b Y : ℝ)

private theorem scales_spec (b w : ℕ) (input : s.regs 1 = .inr ε) (one : s.regs 2 = .inr 1)
    (y : s.regs 4 = .inr (Y : ℝ)) (lg : s.regs 5 = .inr (Y.log2 : ℝ)) :
    ∃ t, Exec w (scales b) s t 10 ∧ Scales b Y ε t ∧ t.mem = s.mem := by
  let a : ℝ := (((b+4 : ℕ) : ℚ) : ℝ)
  let c : ℝ := ((6 : ℚ) : ℝ)
  let f : ℝ := ((4 : ℚ) : ℝ)
  let d : ℝ := (((6*(2^56*b^7) : ℕ) : ℚ) : ℝ)
  let m := c*(a+Y.log2)
  let l := (f*m+c)*Y
  let t := (((((((((s.set 6 (.inr a)).set 6 (.inr (a+Y.log2))).set 7 (.inr c)).set 6
    (.inr m)).set 8 (.inr f)).set 9 (.inr (f*m))).set 9 (.inr (f*m+c))).set 9
    (.inr l)).set 10 (.inr d)).set 10 (.inr (d*l))
  have run : Exec w (scales b) s t 10 := by
    unfold scales
    exact thenDo 9 (exec_rational w _) <|
      thenDo 8 (exec_add (x := a) (y := Y.log2) rfl (by exact lg)) <|
      thenDo 7 (exec_rational w _) <|
      thenDo 6 (exec_mul (x := c) (y := a+Y.log2) rfl rfl) <|
      thenDo 5 (exec_rational w _) <| thenDo 4 (exec_mul (x := f) (y := m) rfl rfl) <|
      thenDo 3 (exec_add (x := f*m) (y := c) rfl rfl) <|
      thenDo 2 (exec_mul (x := f*m+c) (y := Y) rfl (by exact y)) <|
      thenDo 1 (exec_rational w _) <| exec_mul (x := d) (y := l) rfl rfl
  have hm : m = (stages b Y : ℝ) := by
    unfold m c a stages
    push_cast
    ring
  have hl : l = (precision b Y : ℝ) := by
    rw [show l = (f*m+c)*Y from rfl,hm]
    unfold f c precision
    push_cast
    rfl
  refine ⟨t,run,⟨input,one,by rw [← hm]; rfl,?_,by rw [← hl]; rfl,?_⟩,rfl⟩
  · change Sum.inr f = (Sum.inr 4 : ℕ ⊕ ℝ)
    norm_num [f]
  have hd : d*l = (lengthScale b Y : ℝ) := by
    rw [hl]
    unfold d lengthScale iterations
    push_cast
    rfl
  rw [← hd]
  rfl

def settings (r : ℕ) : Workspace.Program :=
  .seq (.op (.alu .mul 11 ![8,10])) <| .seq (.op (.alu .div 11 ![2,11])) <|
  .seq (.op (.const 12 (.rational (8*orderDepth r : ℕ)))) <|
  .seq (.op (.alu .mul 12 ![12,10])) <| .seq (.op (.alu .mul 12 ![12,10])) <|
  .seq (.op (.alu .add 13 ![2,1])) <| .seq (.op (.alu .add 14 ![2,2]))
  (.op (.alu .div 14 ![14,9]))

structure Settings (r T M : ℕ) (δ c : ℝ) (s : Machine) : Prop where
  rate : s.regs 11 = .inr (Balance.rate T)
  rounds : s.regs 12 = .inr (roundCount r T : ℝ)
  factor : s.regs 13 = .inr c
  tolerance : s.regs 14 = .inr (2*δ)
  steps : s.regs 6 = .inr (M : ℝ)

private theorem settings_spec (w r : ℕ) (bp : 0 < b) (yp : 0 < Y) (h : Scales b Y ε s) :
    ∃ t, Exec w (settings r) s t 8 ∧
      Settings r (lengthScale b Y) (stages b Y) (1/(precision b Y:ℝ)) (1+ε) t ∧ t.mem = s.mem := by
  let T : ℝ := lengthScale b Y
  let F : ℝ := precision b Y
  let a : ℝ := (((8*orderDepth r : ℕ) : ℚ) : ℝ)
  have fp : 0 < F := by unfold F precision; positivity
  have tp : 0 < T := by unfold T lengthScale iterations precision; positivity
  let t := (((((((s.set 11 (.inr (4*T))).set 11 (.inr (1/(4*T)))).set 12 (.inr a)).set 12
    (.inr (a*T))).set 12 (.inr (a*T*T))).set 13 (.inr (1+ε))).set 14
    (.inr (1+1))).set 14 (.inr ((1+1)/F))
  have run : Exec w (settings r) s t 8 := by
    unfold settings
    exact thenDo 7 (exec_mul h.four h.scale) <|
      thenDo 6 (exec_div (x := 1) (y := 4*T) (by exact h.one) rfl (by positivity)) <|
      thenDo 5 (exec_rational w _) <|
      thenDo 4 (exec_mul (x := a) (y := T) rfl (by exact h.scale)) <|
      thenDo 3 (exec_mul (x := a*T) (y := T) rfl (by exact h.scale)) <|
      thenDo 2 (exec_add (x := 1) (y := ε) (by exact h.one) (by exact h.input)) <|
      thenDo 1 (exec_add (x := 1) (y := 1) (by exact h.one) (by exact h.one)) <|
      exec_div (x := 1+1) (y := F) rfl (by exact h.denominator) fp.ne'
  refine ⟨t,run,⟨rfl,?_,rfl,?_,h.steps⟩,rfl⟩
  · have eq : a*T*T = (roundCount r (lengthScale b Y) : ℝ) := by
      unfold a T roundCount Weights.rounds
      push_cast
      ring
    rw [← eq]
    rfl
  rw [show 2*(1/(precision b Y:ℝ)) = (1+1)/F by unfold F; ring]
  rfl

def compute (q b r : ℕ) : Workspace.Program := .seq (measure q) (.seq (scales b) (settings r))

theorem compute_spec {q : ℕ} (pos : 0 < ε) (bp : 0 < b) (fit : q < 2^w)
    (input : s.mem q = .inr ε) (r : ℕ) :
    let y := inverse ε
    ∃ t, Exec w (compute q b r) s t (4*exponent ε+26) ∧
      Settings r (lengthScale b y) (stages b y) (1/(precision b y:ℝ)) (1+ε) t ∧ t.mem = s.mem := by
  obtain ⟨a,go,x,one,y,lg,mem⟩ := measure_spec pos fit input
  obtain ⟨d,run,h,md⟩ := scales_spec b w x one y lg
  obtain ⟨t,fin,out,mt⟩ := settings_spec w r bp (inverse_pos ε) h
  exact ⟨_,go.seq (run.seq fin),out,mt.trans (md.trans mem)⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.Setup

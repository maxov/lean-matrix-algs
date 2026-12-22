import GraphAlgorithms.Sampled.Online.Input
import GraphAlgorithms.Sampled.Laplacian.Cholesky

/-! Public factor execution, including the final halt. The output
relation reads the sparse representation from the returned address. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Laplacian (problem prepTime)
noncomputable section
variable {n m r k p pc H B u c : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {s : D} {η δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def factor : Flat.Block 24 := .seq (.cpu prepare) builder

def factorPlan (s : Online.Source) (n m r : ℕ) : Plan :=
  ⟨prepTime n+62+fixed s n m r+1,216+2*Tally.unitTime s⟩

theorem construct (hr : 0 < r) (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (input G b p r (2^src.bits)))
    (hw : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ src.width)
    (space : Space src (n+1) ((m+n)*r) δ) (place : Flat.Placed src program pc factor)
    (f : Discrete.Result (n+1) → ℝ)
    (done : ∀ z F t, Built (problem G b p) r src.width z.1 F t →
      Tally (Flat.step src program) score (pc+factor.size,t) H B δ
        (u+(prepTime n+62)+work src n m r z) (c+Plan.calls z) (f z)) :
    Tally (Flat.step src program) score (pc,s) H B δ u c (joint G hr f) := by
  obtain ⟨y,run,zy,sys,count,radix⟩ := prepare_spec (src := src) zero data hw
  apply Tally.cpu place.left run.within
  apply builder_spec (a := problem G b p) (fun _ => le_rfl) hr zy sys count radix hw space place.right f
  intro z F t out
  have post := done z F t out
  rw [show pc+factor.size = pc+prepare.size+builder.size by simp [factor,Flat.Block.size,add_assoc],
    Plan.calls,← add_assoc c] at post
  exact post

def Returns (w : ℕ) (out : Flat.Exit 24) (cells : Cells) :=
  ∃ ptr, out.1 = .inl ptr ∧ ptr < 2^w ∧ ptr+cells.length ≤ 2^w ∧
    OutputsSlice out.2.mem ptr cells ∧ ∀ v ∈ cells, admissible w v = true

theorem returned {β : Type} {enc : ValueEncoding real β} {val : β} {reg : Reg}
    (out : slice reg enc src.width val s) :
    real.validMove src.width (s.regs reg) = true ∧
      Returns src.width (s.regs reg,s) (enc.encode val) := by
  obtain ⟨p,h,fit,room,mem,valid⟩ := out
  exact ⟨by rw [h]; exact decide_eq_true fit, p,h,fit,room,mem,valid⟩

def FactorRep (w : ℕ) (z : Discrete.Result (n+1)) (out : Flat.Exit 24) :=
  ∃ F : Raw n n, Represents z.1 F ∧ (∃ L, Laplacian.Encodes F L ∧ Schur.nnz L ≤ n+z.1.draws) ∧
    Returns w out (resultEnc.encode ⟨n,F⟩)

def machine (src : Online.Source) (code : Flat.Block 24) (reg : Reg) :=
  Flat.step src (code.program reg)

def entry (G : Graph n m) (b : Vec n) (p r : ℕ) (src : Online.Source) : Flat.State 24 :=
  (0,MatrixAlgorithms.initial (input G b p r (2^src.bits)))

abbrev Execution (G : Graph n m) (hr : 0 < r) (s : Online.Source) (k : ℕ) (δ : ℝ)
    (plan : Plan) (code : Flat.Block 24) (out : Reg) (x : Flat.State 24)
    (rep : Discrete.Result (n+1) → Flat.Exit 24 → Prop) :=
  Contract (machine s code out) x (joint G hr) rep (plan.meanTime n m r)
    (2*Plan.samples n m r) (plan.deadline n m r k) (Plan.loss n m r k δ)

theorem factor_spec (G : Graph n m) (b : Vec n) (p : ℕ) (hr : 0 < r)
    (accuracy : Accuracy n r k η) (nn : 0 ≤ δ)
    (hw : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ src.width)
    (space : Space src (n+1) ((m+n)*r) δ) (fit : factor.size < 2^src.width) :
    Execution G hr src k δ (factorPlan src n m r) factor 7 (entry G b p r src)
      (FactorRep src.width) := by
  apply Plan.contract _ nn accuracy
  intro v H f nf ok
  apply construct (src := src) (G := G) (b := b) (p := p) (u := 0) (c := 0) hr
    rfl (initial_slice _) hw space (.top factor 7 fit)
  intro z F t out
  rw [zero_add]
  obtain ⟨valid,mem⟩ := returned (src := src) out.output
  apply Plan.finish _ nn _ (by omega) (factor.halt 7 fit valid) (nf z)
    (ok z _ ⟨F,out.represents,Laplacian.encoded G hr (out.path (fun _ => le_rfl) hr) out.represents,mem⟩)
  unfold factorPlan Plan.time work
  simp only
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

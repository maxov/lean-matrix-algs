import Algorithms.Laplacian.Variants.Grid.Solve
import Algorithms.Laplacian.Variants.Grid.Shifted
import Algorithms.Laplacian.Solve.Refinement.Register

/-! Shifted solves on a compact word buffer. The solver overwrites its
workspace. It takes its threshold in one protected register. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic MatrixAlgorithms.SparseFactor
open Radix (layout)
open Refinement (cache resultPtr thresholdAt)
noncomputable section
variable {n m r k p w : ℕ} {G : Graph n m} {d b : Vec n}
  {s : D} {x : ℕ → Fin (Discrete.alphabet n m r k)}

def parameters (a : Refinement.Problem) (r k : ℕ) : Cells :=
  Refinement.enc.encode a ++ [.inl r, .inl (Discrete.alphabet a.n a.m r k),
    .inl (Discrete.limit a.n a.m r k)]

def loaded : Block := .seq (buildFrom convert) Refinement.query

theorem loaded_spec (pos : ∀ i, 0 < d i) (hr : 0 < r) (hw : Wide n m r p k w)
    (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (parameters (systemInput G d b p) r k))
    (buffer : raw (layout (systemInput G d b p) r) x (Discrete.limit n m r k) s)
    (good : Discrete.ShiftedGood G d r k (Discrete.path x Fin.succ (Elim.setup G d pos r hr))) :
    let a := systemInput G d b p
    let z := (Discrete.path x Fin.succ (Elim.setup G d pos r hr)).1
    ∃ t, ∃ F : Raw n n, ExecWithin w loaded s t (solveTime n m r k p - 1) ∧
      Represents z F ∧ OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      t.regs 17 = .inl (resultPtr a F) ∧
      OutputsSlice t.mem (resultPtr a F) (vectorEnc.encode (List.ofFn (Refinement.answer a F))) ∧
      thresholdAt (resultPtr a F) n < 2^w := by
  let a := systemInput G d b p
  obtain ⟨high,low,large,mul⟩ := width_limits hw
  obtain ⟨wide,old,fit,_⟩ := Radix.space a r low
  unfold parameters at input
  obtain ⟨sys,suffix⟩ := MatrixAlgorithms.split input
  rw [Refinement.size,zero_add,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at suffix
  obtain ⟨v,pre,z,data,num,tape⟩ := convert_spec (a := a) zero sys suffix.1
    suffix.2.1 suffix.2.2.1 buffer wide old fit (min_le_left _ _) large mul
  have size : (Elim.setup G d pos r hr).edges.length ≤ (m+n)*r :=
    split_size (Schur.grounded G d (fun i => (pos i).le)) r hr
  have cap := Discrete.path_cap x Fin.succ size
  change _ ≤ 0 + n*((m+n)*r) at cap
  rw [zero_add] at cap
  have valid := le_min (cap.trans (Nat.mul_le_mul_right _ (Nat.le_succ n))) good.2.1
  obtain ⟨u,F,build,rep,_,sys',packed,h,sz⟩ :=
    buildFrom_spec G b p (shift := d) (fun i => (pos i).le) hr hw x
      (pre.within.mono (Nat.le_add_left ..)) z data num tape valid
  obtain ⟨_,room,bits⟩ := fits_scale a r high
  have enough := room_of_cap (a := a) (r := r) (F := F) sz room
  obtain ⟨t,query,⟨q,ptr,_,_,vec,_⟩,out,_,_,last⟩ :=
    Refinement.query_spec a F h sys' packed ⟨enough,bits⟩
  obtain rfl := Sum.inl.inj (ptr.symm.trans last)
  refine ⟨_,F,(build.seq (query.mono (cost_mono (rep.length.trans good.2.1) n m p))).mono ?_,
    rep,out,last,vec,enough⟩
  have hd := good.2.1
  have hs := good.2.2
  unfold solveTime buildTime Radix.allowance
  unfold Elim.setup at hd hs
  unfold Elim.setupNonneg
  omega

def checked : Code real 25 :=
  .seq (Registers.rename (Registers.initial (by decide : 24 ≤ 25)) loaded) Refinement.verifyRegister

def checkedTime (n m r k p : ℕ) := solveTime n m r k p + overhead n m

theorem checked_spec {s : Data real 25} {τ : ℝ}
    (pos : ∀ i, 0 < d i) (hr : 0 < r) (hw : Wide n m r p k w)
    (zero : s.regs 0 = .inl 0) (target : s.regs 24 = .inr τ)
    (input : OutputsSlice s.mem 0 (parameters (systemInput G d b p) r k))
    (buffer : raw (layout (systemInput G d b p) r) x (Discrete.limit n m r k)
      (Registers.view (Registers.initial (by decide : 24 ≤ 25)) s))
    (good : Discrete.ShiftedGood G d r k (Discrete.path x Fin.succ (Elim.setup G d pos r hr))) :
    let a := systemInput G d b p
    let z := (Discrete.path x Fin.succ (Elim.setup G d pos r hr)).1
    ∃ t, ∃ F : Raw n n, ExecWithin w checked s t (checkedTime n m r k p - 1) ∧
      Represents z F ∧ slice 17 Refinement.checkedEnc w
        (List.ofFn (Refinement.answer a F),Refinement.verdict a (Refinement.answer a F) τ) t := by
  let a := systemInput G d b p
  obtain ⟨u,F,run,rep,front,ptr,vec,room⟩ := loaded_spec pos hr hw zero input buffer good
  obtain ⟨v,call,eq,keep⟩ := Registers.invokeWithin (x := s) (by decide : 24 ≤ 25) run
  rw [← eq] at front ptr vec
  obtain ⟨t,check,out⟩ := Refinement.verifyRegister_spec (s := v) (a := a)
    (y := Refinement.answer a F) front ptr vec ((keep 24 (by decide)).trans target)
    (Nat.le_add_right ..) room
  refine ⟨_,F,(call.seq check).mono ?_,rep,out⟩
  change solveTime n m r k p - 1 + overhead n m ≤ _
  unfold checkedTime solveTime buildTime Radix.allowance
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

import Algorithms.Laplacian.Execution.Fallback

/-! Completed runs and the bounded driver. Expiry counts against the accuracy budget. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Filter Topology
noncomputable section
variable {n m r k p : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {δ η ε : ℝ} {hr : 0 < r} {plan : Plan}
    {code : Flat.Block 24} {ret backup : Reg} {x : Flat.State 24}
    {rep : Discrete.Result (n+1) → Flat.Exit 24 → Prop} {valid accurate : Flat.Exit 24 → Prop}

structure Verified (G : Graph n m) (hr : 0 < r) (s : Online.Source) (k : ℕ) (η δ : ℝ)
    (plan : Plan) (code : Flat.Block 24) (ret backup : Reg) (x : Flat.State 24)
    (rep : Discrete.Result (n+1) → Flat.Exit 24 → Prop)
    (valid accurate : Flat.Exit 24 → Prop) : Prop where
  accuracy : Accuracy n r k η
  execution : Execution G hr s k δ plan code ret x rep
  fallback : Fallback.Fits s n
  defaultValid : valid (Fallback.out s n backup)
  wellFormed : ∀ z a, rep z a → valid a
  success : ∀ z a, rep z a → Spectral G η z.1 → accurate a

def bounded (s : Online.Source) (code : Flat.Block 24) (ret backup : Reg)
    (x : Flat.State 24) (n fuel : ℕ) :=
  resolve (Fallback.out s n backup) <$> Online.run (machine s code ret) fuel x

namespace Verified
variable (h : Verified G hr src k η δ plan code ret backup x rep valid accurate)

include h

theorem terminates : AlmostSure (machine src code ret) x := h.execution.terminates

theorem exact (f : Discrete.Result (n+1) → ℝ) (g : Flat.Exit 24 → ℝ)
    (lo : ∀ z, 0 ≤ f z) (hi : ∀ z, f z ≤ 1) (same : ∀ z a, rep z a → g a = f z) :
    Tendsto (fun t => (Online.run (machine src code ret) t x).expectReal (observed g))
      atTop (𝓝 (joint G hr f)) :=
  h.execution.exact_law f g lo hi (joint_complement G hr f) same

private theorem failure (z : Discrete.Result (n+1)) (a : Flat.Exit 24) (ha : rep z a) :
    failureIndicator (accurate a) ≤ failureIndicator (Spectral G η z.1) := by
  unfold failureIndicator
  split_ifs <;> norm_num1
  exact False.elim (by apply_assumption; exact h.success z a ha (by assumption))

theorem exact_failure (t : ℕ) :
    (Online.run (machine src code ret) t x).expectReal
      (observed fun a => failureIndicator (accurate a)) ≤ 1/(k:ℝ) :=
  (h.execution.completed (fun z => failureIndicator (Spectral G η z.1)) _
    (by intro; unfold failureIndicator; split <;> simp) h.failure t).trans
    (joint_spectral G hr h.accuracy)

theorem timeout :
    (Online.run (machine src code ret) (plan.deadline n m r k) x).expectReal unfinished ≤
      Plan.loss n m r k δ := by
  have b := h.execution.deadline (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl) _ le_rfl
  rw [joint_const,zero_add] at b
  have eq : unfinished (α := Flat.Exit 24) = fun a => a.result.elim 1 (fun _ => 0) := by
    funext a; cases e : a.result <;> simp [unfinished,e]
  rwa [eq]

theorem always :
    ∀ a ∈ (bounded src code ret backup x n (plan.deadline n m r k)).support, valid a :=
  h.execution.well_formed valid _ h.defaultValid h.wellFormed _

theorem bounded_failure :
    (bounded src code ret backup x n (plan.deadline n m r k)).expectReal
      (fun a => failureIndicator (accurate a)) ≤ 1/(k:ℝ) + Plan.loss n m r k δ :=
  (h.execution.bounded (fun z => failureIndicator (Spectral G η z.1)) _
    (by intro; unfold failureIndicator; split <;> simp)
    (by intro; unfold failureIndicator; split <;> simp) h.failure _).trans
    (add_le_add (joint_spectral G hr h.accuracy) le_rfl)

end Verified

def HasFactor (n w : ℕ) (out : Flat.Exit 24) :=
  ∃ F : Raw n n, Returns w out (resultEnc.encode ⟨n,F⟩)

def GoodFactor (G : Graph n m) (η : ℝ) (w : ℕ) (out : Flat.Exit 24) :=
  ∃ F : Raw n n, Returns w out (resultEnc.encode ⟨n,F⟩) ∧ Laplacian.Approximates G η F

open MatrixAlgorithms.Operator

/-- The row count in the emitted COO header. -/
def entriesAt (out : Flat.Exit 24) : ℕ :=
  out.1.elim (fun ptr => (out.2.mem (ptr+1)).elim id (fun _ => 0)) (fun _ => 0)

theorem entries_returned {w : ℕ} {out : Flat.Exit 24} {F : Raw n n}
    (h : Returns w out (resultEnc.encode ⟨n,F⟩)) : entriesAt out = F.ops.length := by
  obtain ⟨ptr,e,_,_,mem,_⟩ := h
  change OutputsSlice _ ptr (cellsEnc.encode (cells F.ops F.pivot)) at mem
  rw [cells_encode,outputsSlice_cons] at mem
  have rest := mem.2
  change OutputsSlice _ _ ((indexEnc.encode (indices (entries F.ops).row) ++ _) ++ _) at rest
  rw [index_cells,List.cons_append,List.cons_append,outputsSlice_cons] at rest
  unfold entriesAt
  rw [e,Sum.elim_inl,rest.1]
  rfl

theorem mean_entries (h : Execution G hr src k δ plan code ret x (FactorRep src.width))
    (t : ℕ) : (Online.run (machine src code ret) t x).expectReal
      (observed fun a => (entriesAt a : ℝ)) ≤ meanBound n m r := by
  refine (h.completed (fun z => ↑z.1.draws) _ (by intro; positivity) ?_ t).trans
    (mean_draws G hr)
  rintro z a ⟨F,hF,_,out⟩
  rw [entries_returned out]
  exact_mod_cast hF.length

theorem bounded_entries (h : Execution G hr src k δ plan code ret x (FactorRep src.width))
    (fb : Fallback.Fits src n) (t : ℕ) :
    (bounded src code ret 0 x n t).expectReal (fun a => (entriesAt a : ℝ)) ≤ meanBound n m r := by
  unfold bounded
  rw [Cslib.ProbComp.expectReal_map]
  refine (Cslib.ProbComp.expectReal_mono_on_support ?_).trans (mean_entries h t)
  intro a _
  cases e : a.result <;> simp [resolve,observed,e,entries_returned (Fallback.factor fb),Fallback.blank]

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

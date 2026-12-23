import Applications.Discrepancy.Projection.Matrix.Input

/-! The full projection from the unfiltered constraints. We bound all
three products, the shared inverse, row selection and the output header. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

def projector : Prog := .seq read (.seq project header.program)

def projectBudget (n d : ℕ) := 8+(projectCost n d n+7)
def units (n d : ℕ) := n*(n+1)^2*(n+d+1)+(n+1)*d^2+d

def projectEntry : Rep Q 48 Request := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (request.encode a) ∧
    Capacity w (afterRows a.n a.d) a.n a.d

def output (a : Request) : Square ℚ := ⟨a.d,projection a.J a.weights⟩

theorem projectCost_le (le : k ≤ n) : projectCost n d k ≤ projectCost n d n := by
  unfold projectCost applyCost productsCost transCost gramCost combineCost
    mulCost MatrixAlgorithms.Rational.productTime Elimination.invTime
  gcongr

theorem realizes_projector : Realizes projector projectEntry (slice 38 (squareEnc ℚ)) output
    (fun a => projectBudget a.n a.d) (fun _ _ => True) := by
  rintro w ⟨n,d,J,v⟩ s ⟨zero,cells,h⟩
  change Capacity w (afterRows n d) n d at h
  have l := h.layout
  have fit := l.fit
  unfold workBase start at fit
  have sp := h.space (card_le (select J).1)
  obtain ⟨a,init,args,mat,wts,_⟩ := read_spec (w := w) (J := J) (v := v) zero cells (by omega)
  obtain ⟨c,run,g,data,_⟩ := project_spec l args mat wts sp (by unfold afterRows src; omega)
  obtain ⟨t,save,_,out,_⟩ := header.spec (A := projection J v)
    (p := prodPtr (workBase (afterRows n d) n d) (rowCount J) d+d*rowCount J)
    g.one g.cols g.cols g.mat l.cols l.cols data
  exact ⟨_,init.within.seq ((run.mono (projectCost_le (card_le _))).seq save.within),out,trivial⟩

theorem projectBound (n d : ℕ) : projectBudget n d+1 ≤ 500*(units n d+1) := by
  unfold projectBudget projectCost applyCost productsCost transCost gramCost combineCost
    mulCost MatrixAlgorithms.Rational.productTime subCost loopCost attemptCost
    rankTime formTime Elimination.invTime units
  ring_nf
  omega

theorem capacity (hw : Cslib.WordRAM.logWidth 11 (units n d) ≤ w)
    (lo : afterRows n d ≤ b) (hi : b ≤ afterRows n d+3+d*d) :
    Capacity w b n d := by
  have hw' : Cslib.WordRAM.logWidth 8 (units n d) ≤ w :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 11)).trans hw
  have h := (space_of_width hw').2
  refine ⟨lo,?_,?_,?_⟩
  all_goals
    simp only [last,matrixPtr,prodPtr,invPtr,gramPtr,workBase,start,afterRows,src,units] at *
    ring_nf at h hi ⊢
    omega

theorem projectorPC : projector.size < 2^11 := by decide

theorem project_work : UniformComputableInOLogWord request (squareEnc ℚ) output
    (fun a => units a.n a.d) (·+1) := by
  apply realizes_projector.work (by decide) projectorPC (by decide : 0 < 500)
  · exact fun _ _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,capacity hw le_rfl (by omega)⟩
  · exact fun _ => projectBound _ _


end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

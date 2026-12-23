import Applications.Discrepancy.Projection.Columns.Start

/-! Full column selection. The cost uses the actual number of accepted
basis rows, columns examined and output coordinates. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def program : Prog :=
  .seq beginScan <| .seq project <| .seq setup <| .seq products run

def cost (n d rows tests len : ℕ) :=
  12+(projectCost n d rows+(12+((mulCost n d d+mulCost d d d)+runCost n d tests len)))

def entry : Rep Q 48 Problem := fun w x s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode x) ∧
  Capacity w (base x.n x.d) x.n x.d ∧ Space w (matrixBase (base x.n x.d) x.J) x.n x.d

def result (x : Problem) :=
  let z := scanColumns x.J x.weights x.E
  pack z.2 z.1

def budget (x : Problem) :=
  let z := scanColumns x.J x.weights x.E
  cost x.n x.d (rowCount x.J) z.2 (length z.1)

theorem program_spec (h : Capacity w (base n d) n d) (sp : Space w (matrixBase (base n d) J) n d)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (input.encode ⟨⟨n,d,J,v⟩,E⟩)) :
    let z := scanColumns J v E
    ∃ t, ExecWithin w program s t (cost n d (rowCount J) z.2 (length z.1)) ∧
      slice 41 encoding w (pack z.2 z.1) t ∧
      ∀ j x, z.1 = some (j,x) → z.2 = j.val+1 ∧ x = normalize ((projection J v).col j) := by
  obtain ⟨a,init,args,mat,wt,en,rows⟩ := begin_spec h zero data
  have sep : 1+d ≤ base n d := by unfold base energyBase afterRows src; omega
  obtain ⟨u,form,g,pr,rest⟩ := project_spec h.layout args mat wt (h.space (card_le _)) sep
  have rd := (rest (d+1) (by unfold base energyBase afterRows src; omega)).trans rows
  obtain ⟨x,go,head,mem⟩ := setup_spec sp g.one g.cols g.mat rd
  have lo : ∀ i, i < base n d → x.mem i = a.mem i :=
    fun i hi => (congrFun mem i).trans (rest i hi)
  have minput : ArrayAt x w (src d) (flat J) :=
    ⟨mat.fit,fun i => (lo _ (by unfold base energyBase afterRows; omega)).trans (mat.cell i)⟩
  have winput : ArrayAt x w 1 v := ⟨wt.fit,fun i => (lo _ (by omega)).trans (wt.cell i)⟩
  have einput : ArrayAt x w (energyBase n d) (flat E) :=
    ⟨en.fit,fun i => (lo _ (by unfold base; omega)).trans (en.cell i)⟩
  obtain ⟨y,build,inputs,out⟩ := products_spec sp head minput winput einput (pr.keep mem)
  obtain ⟨t,scan,out,answer⟩ := run_spec inputs out (by unfold resultBase ep jp; omega) sp.room
  exact ⟨_,init.within.seq (form.seq (go.within.seq (build.within.seq scan))),out,answer⟩

theorem realizes : Realizes program entry (slice 41 encoding) result budget (fun _ _ => True) := by
  rintro w ⟨⟨n,d,J,v⟩,E⟩ s ⟨zero,data,h,sp⟩
  obtain ⟨_,run,out,_⟩ := program_spec (J := J) (v := v) (E := E) h sp zero data
  exact ⟨_,run,out,trivial⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

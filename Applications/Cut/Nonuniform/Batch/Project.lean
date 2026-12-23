import Applications.Cut.Nonuniform.Batch.Signs

/-! Read the first sign block and project to the low row. The output
starts at address 3, immediately before the distances and grid rows. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

variable {u : Fin a.m}

def project : Prog := .seq locateRow (.seq arguments (lift Project.project))

def projectCost (a : Input) := 8+(4+Project.projCost a.n (factor a.A).1)

abbrev Args (s : X) (w : ℕ) (a : Input) (u : Fin a.m) :=
  TrialRAM.Inputs s w (ceiling a) (nextBits a u.val) (row a u.val) (dist a)
    (Project.projection (factor a.A).2 (TrialRAM.first a.A (tape a u)))
    (TrialRAM.second a.A (tape a u))

theorem project_spec (h : Ready s w a) (idx : s.regs 47 = .inl u.val) :
    ∃ b, Exec w project s b (projectCost a) ∧ Ready b w a ∧ b.regs 47 = .inl u.val ∧
      Args b w a u ∧ ∀ j, low a.n ≤ j → b.mem j = s.mem j := by
  obtain ⟨b,prep,f,src,sign,dst,ptr,one⟩ := locateRow_spec h idx
  have hb : Ready b w a := h.keep (p := rows a)
    (fun i hi live => f.reg i (by simp; omega))
    ⟨fun _ _ _ => congrFun f.mem_eq _,fun _ _ _ => congrFun f.mem_eq _⟩ le_rfl
  obtain ⟨c,setup,g,k⟩ := arguments_spec hb.toCache
  have mem := k.mem_eq.trans f.mem_eq
  have bits := h.fit.bits u
  have l := low_signs a
  have below : 3+a.n ≤ low a.n := by
    unfold low MeshRAM.inner MeshRAM.keys MeshRAM.table
    omega
  have free := h.fit.table
  unfold MeshRAM.table at free
  have t : Project.TapeAt (view c) w (startBits a u.val) (TrialRAM.first a.A (tape a u)) :=
    ⟨(k.reg 5 (by decide)).trans src,(k.reg 7 (by decide)).trans one,
      (Nat.le_add_right ..).trans_lt bits,fun v => (congrFun mem _).trans (first_bit h u v)⟩
  obtain ⟨d,run,_,away,vec⟩ := Project.project_spec g t (r := 3)
    ((k.reg 6 (by decide)).trans ptr) (by omega) (Or.inr (below.trans h.free))
    (Or.inr (by unfold startBits; omega))
  let e := Registers.merge bank c d
  have out (j : ℕ) (hj : 3+a.n ≤ j) : e.mem j = s.mem j :=
    (away j (Or.inr hj)).trans (congrFun mem j)
  have reg (i : Fin 48) (hi : 28 ≤ i) : e.regs i = b.regs i :=
    (high c d i hi).trans (k.reg i (by simp; omega))
  have he : Ready e w a := hb.keep (p := rows a) (fun i hi _ => reg i hi)
    ⟨fun j hj _ => (away j (Or.inr (by unfold MeshRAM.table at hj; omega))).trans (congrFun k.mem_eq _),
     fun j hj _ => (away j (Or.inr (below.trans hj))).trans (congrFun k.mem_eq _)⟩ le_rfl
  refine ⟨e,prep.seq (setup.seq (Registers.exec bank run)),he,
    (reg 47 (by decide)).trans ((f.reg 47 (by decide)).trans idx),
    ⟨he.regs.zero,he.regs.one,he.regs.dim,he.count,he.regs.top,
      (reg 33 (by decide)).trans sign,(reg 34 (by decide)).trans dst,⟨vec.fit,vec.cell⟩,
      he.data,he.radii,second_bit he u,above a,?_,?_,bits,h.fit.row u⟩,
    fun j hj => out _ (below.trans hj)⟩
  · unfold nextBits startBits
    omega
  · unfold row
    rw [rows_eq]
    omega

end SC.BatchRAM

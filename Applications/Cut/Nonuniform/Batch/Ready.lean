import Applications.Cut.Nonuniform.Batch.Radii

/-! One initialization for every trial. The two protected memory
intervals contain the distances and all high data before a score row. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


def prepare : Prog := .seq factorize (.seq cache (.seq measure enumerate))

def prepCost (a : Input) := factorCost a+(10+(measureCost a+enumCost a))

theorem prepare_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (encoding.encode a)) (fit : Fits w a) :
    ∃ b, ExecWithin w prepare s b (prepCost a) ∧ Ready b w a := by
  obtain ⟨b,run,h⟩ := factorize_spec zero input fit
  obtain ⟨c,save,g⟩ := cache_spec h fit
  obtain ⟨d,measureRun,k,t⟩ := measure_spec g
  obtain ⟨e,enum,u⟩ := enumerate_spec k t
  exact ⟨_,run.seq (save.within.seq (measureRun.within.seq enum)),u⟩

def Same (s b : X) := ∀ i : Fin 48, 28 ≤ i → i ≤ 32 ∨ 40 ≤ i ∧ i ≤ 46 →
    b.regs i = s.regs i

def Protected (s b : X) (a : Input) (p : ℕ) :=
  (∀ j, MeshRAM.table a.n ≤ j → j < MeshRAM.keys a.n → b.mem j = s.mem j) ∧
  (∀ j, low a.n ≤ j → j < p → b.mem j = s.mem j)

theorem earlier (a : Input) : ceiling a+scales a ≤ rows a :=
  (afterScales a).trans (Nat.le_add_right ..)

theorem Ready.keep (h : Ready s w a) (k : Same s b) (mem : Protected s b a p) (le : rows a ≤ p) :
    Ready b w a := by
  have lo := above a
  have up := earlier a
  refine ⟨h.toCache.keep (fun i hi live => k i hi (by omega))
    (fun j hj lt => mem.2 _ hj (by omega))
    (fun j hj lt => mem.2 _ (by unfold destination at hj; omega) (by omega)),
    (k 31 (by decide) (by decide)).trans h.count,⟨h.data.fit,?_⟩,⟨h.radii.fit,?_⟩⟩
  · intro u
    exact (mem.1 _ (Nat.le_add_right ..) (by unfold MeshRAM.keys; omega)).trans (h.data.cell u)
  · intro u
    have lu : u.val < scales a := u.isLt
    exact (mem.2 _ (by omega) (by omega)).trans (h.radii.cell u)

end SC.BatchRAM

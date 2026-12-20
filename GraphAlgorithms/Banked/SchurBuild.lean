import GraphAlgorithms.Banked.SchurUpdate

/-! Package exact elimination as a factor builder. For a singular input a
zero diagonal slot is set to one for storage. The transformed RHS vanishes
there on consistent inputs. No spectral guarantee is asserted on the nullspace. -/
namespace RealRAM.Schur.RAM
noncomputable section
open MatrixAlgorithms.SparseFactor Matrix
variable {n m p : ℕ} {G : Graph n m} {d b : Vec n} {A : Mat n} {s : Memory}

theorem complete (n : ℕ) : Complete (order n) := List.mem_finRange

def raw (A : Mat n) := build A (order n)

def safe (z : ℝ) := if z = 0 then 1 else z

theorem safe_pos {z : ℝ} (hz : 0 ≤ z) : 0 < safe z := by
  unfold safe
  split
  · exact one_pos
  · exact lt_of_le_of_ne hz (Ne.symm ‹_›)

def packed (h : Network A) : Factor n :=
  ⟨(raw A).ops,fun i => safe (pivots (raw A) i),
    fun i => safe_pos ((build_network h (order n)).diag i)⟩

theorem packed_length (h : Network A) : (packed h).ops.length ≤ n*n := by
  simpa [packed, raw, order] using length_bound A (order n)

theorem packed_eq (h : Network A) (pos : Strict A) : packed h = factor h pos (order n) := by
  have eq : (fun i => safe (pivots (raw A) i)) = pivots (raw A) := by
    funext i
    exact ite_eq_right (positive h pos (order n) i).ne'
  unfold packed factor
  exact Factor.mk.injEq .. |>.mpr ⟨rfl,eq⟩

theorem packed_good (h : Network A) (pos : Strict A) : Good (packed h) A := by
  rw [packed_eq h pos]
  exact good h pos (complete n)

theorem packed_solve (h : Network A) (pos : Strict A) (b : Vec n) :
    A *ᵥ correct (packed h) b = b := by
  rw [packed_eq h pos]
  exact solve h pos (complete n) b

theorem packed_consistent (h : Network A) (hb : ∃ z, A *ᵥ z = b) :
    A *ᵥ correct (packed h) b = b := by
  have solved := solve_consistent h (complete n) hb
  have compat := (solve_iff h (complete n) b).mp solved
  have eq : divide (packed h).pivot (MatrixAlgorithms.SparseFactor.run (raw A).ops b) =
      divide (pivots (raw A)) (MatrixAlgorithms.SparseFactor.run (raw A).ops b) := by
    funext i
    change _ / safe (pivots (raw A) i) = _ / pivots (raw A) i
    by_cases hz : pivots (raw A) i = 0
    · have zero : MatrixAlgorithms.SparseFactor.run (raw A).ops b i = 0 := compat i hz
      simp [zero]
    rw [safe,ite_eq_right hz]
  unfold correct
  rw [show (packed h).ops = (raw A).ops from rfl,eq]
  exact solved

def init : Extended 0 := Code.storeNat 0 (.lit 3) (.lit 0)

theorem init_spec :
    Hoare init (fun s => Input G d b s ∧ s.nat 0 2 = p ∧ Holds 1 (Dense.flat A) s)
      (Data G d b p A []) 3 := by
  rintro s ⟨h,hp,x⟩
  have g := h.graph
  refine ⟨?_, le_rfl⟩
  change Data G d b p A [] (s.writeNat 0 3 0)
  exact ⟨⟨⟨g.vertices,g.edges,g.src,g.dst,g.weight⟩,h.diag,h.rhs⟩,hp,x,
    ⟨rfl, by simp, by simp, by simp⟩⟩

/-- The RAM has total division. z + (1 - z/z) agrees with z at all
positive pivots, and returns one at a zero pivot. -/
def safeExpr : ScalarExpr 1 true := ScalarExpr.add (entry idx idx)
  (.sub .one (.div (entry idx idx) (entry idx idx)))

def finish := tabulate (header 0) 6 safeExpr ;; copyVec 6 1

def Ready (G : Graph n m) (d b : Vec n) (p : ℕ) (F : Factor n) : Assertion :=
  fun s => Input G d b s ∧ s.nat 0 2 = p ∧ Stored F s

theorem finish_spec (h : Network A) :
    Hoare finish (Data G d b p (raw A).mat (raw A).ops)
      (Ready G d b p (packed h)) ((3 + n*29) + (3 + n*6)) := by
  apply liftHoare
  intro s hs
  apply (tabulate_spec emptyEnv s (header 0) 6 safeExpr (packed h).pivot
    hs.input.graph.vertices ?_).bind
  · rintro t ⟨f,piv⟩
    have ht := hs.input.keep f (by decide)
    apply (copy_spec t 6 1 _ ht.graph.vertices piv).post
    rintro u ⟨g,y⟩
    have tab := (hs.table.keep f (by decide)).keep g (by decide)
    exact ⟨ht.keep g (by decide),by rw [g.nat,f.nat,hs.precision],
      ⟨tab.count,tab.dst,tab.src,tab.weight,y⟩⟩
  intro i t f _
  have val : (entry idx idx).read (RealRAM.push i.val emptyEnv) t = pivots (raw A) i := by
    change t.scalar 1 (i.val + t.nat 0 0 * i.val) = _
    rw [f.nat,hs.input.graph.vertices]
    exact Dense.cell (f.keep (by decide) hs.mat) i i
  change (entry idx idx).read (RealRAM.push i.val emptyEnv) t + (1 - (entry idx idx).read (RealRAM.push i.val emptyEnv) t /
    (entry idx idx).read (RealRAM.push i.val emptyEnv) t) = safe (pivots (raw A) i)
  rw [val,safe]
  split
  · simp [‹pivots (raw A) i = 0›]
  · rw [div_self ‹_›]; ring

def compile := init ;; stages ;; finish

theorem compile_spec (h : Network A) :
    Hoare compile (fun s => Input G d b s ∧ s.nat 0 2 = p ∧ Holds 1 (Dense.flat A) s)
      (Ready G d b p (packed h)) (12 + 52*n + 46*n^2 + 84*n^3) := by
  have eq : 3 + (stagesTime n + ((3 + n*29) + (3 + n*6))) = 12 + 52*n + 46*n^2 + 84*n^3 := by
    change 3 + ((3 + n*((3+n*46 + ((6 + n*n*78) + (6 + n*n*6))) + 2)) +
      ((3 + n*29) + (3 + n*6))) = _
    ring
  rw [← eq]
  exact init_spec.seq ((all_spec h).seq (finish_spec h))

end
end RealRAM.Schur.RAM

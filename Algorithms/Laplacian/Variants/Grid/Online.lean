import Algorithms.Laplacian.Variants.Grid.Resident
import Algorithms.Machine.Randomness.Online.WordTable
import Algorithms.Machine.Record.Fold

/-! Fill a checked solver's compact pool in place using a live
one-bit source. The distribution holds for every continuation. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat Cslib.GenericRAM.Algebraic
variable {n m r k p h w v pc H T l : ℕ} {G : Graph n m} {d b : Vec n}
    {a : Fin 9 ↪ Fin l} {x : Data l} {prog : Program l} {score : Score (Exit l)}
    {τ : ℝ} {wide : 2^1 < 2^v}

def poolOffset (n m r : ℕ) :=
  let size := (n+1)*((m+n)*r)
  let cache := COO.width m+n+1+n+1
  (⟨cache+size+size+1+1⟩ : Arena (n+1) ((m+n)*r)).pool

def draw (a : Fin 9 ↪ Fin l) (h n m r k : ℕ) :=
  WordTable.generate a (h+25+poolOffset n m r) (Discrete.count n m r k) (Discrete.bits n m r k)

def drawTime (src : Online.Source) (n m r k : ℕ) :=
  5+WordTable.time src (Discrete.count n m r k) (Discrete.bits n m r k)

def queries (n m r k : ℕ) := Discrete.bits n m r k * Discrete.count n m r k

abbrev Table (n m r k : ℕ) :=
  Discrete.Words n m r k (Discrete.alphabet n m r k)

structure SuppliedAt (G : Graph n m) (d b : Vec n) (p : ℕ) (τ : ℝ) (h : ℕ)
    (words : Table n m r k) (z : Data l) : Prop where
  front : Cslib.GenericRAM.OutputsSlice z.mem (h+25) (checkedJob (systemInput G d b p) τ r k).front
  pool : ∀ i, z.mem (h+25+((Radix.layout (systemInput G d b p) r).pool+i.val)) = .inl (words i).val

theorem draw_spec (place : Placed (Source.coin v wide) prog pc (draw a h n m r k))
    (input : Cslib.GenericRAM.OutputsSlice x.mem (h+25) (checkedJob (systemInput G d b p) τ r k).front)
    (hn : 0 < n) (hw : Wide n m r p k w) (space : h+25+2^w ≤ 2^v)
    (f : Table n m r k → ℝ) (done : ∀ t z, SuppliedAt G d b p τ h t z →
      (∀ j, j < h ∨ h+25+2^w ≤ j → z.mem j = x.mem j) →
      (∀ j, (∀ i, a i ≠ j) → z.regs j = x.regs j) →
      Bound (step (Source.coin v wide) prog) score (pc+(draw a h n m r k).size,z) H T (f t)) :
    Bound (step (Source.coin v wide) prog) score (pc,x) H
      (drawTime (Source.coin v wide) n m r k+T)
      (score.pay (drawTime (Source.coin v wide) n m r k) (queries n m r k) + Random.mean f) := by
  have fit : poolOffset n m r+Discrete.count n m r k < 2^w := buffer_fits G b p hw
  have sep : (checkedJob (systemInput G d b p) τ r k).front.length ≤ poolOffset n m r :=
    front_before_pool _ _ _ _ hn
  have high : 2^Discrete.bits n m r k < 2^w := (width_limits hw).2.2.1
  refine WordTable.generate_spec place (by omega) (by omega) f ?_
  intro t z written
  refine done t z ⟨?_,?_⟩ (fun j hj => written.frame j (by omega)) written.regs
  · exact RAMLib.Algebraic.Record.keepSlice input (fun j _ hj => written.frame j (by omega))
  · intro i
    rw [← Nat.add_assoc]
    exact written.cells i

end GraphAlgorithms.Elim.Incidence.Machine.Stream

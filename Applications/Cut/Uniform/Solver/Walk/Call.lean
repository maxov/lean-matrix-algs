import Applications.Cut.Uniform.Solver.Reuse
import Applications.Cut.Uniform.Solver.Reload
import Applications.Cut.Uniform.Game.NumericalRun

/-! Supply a new right-hand side to the fixed walk. The diagonal
is the resident all-ones column. The master ticket table is unchanged. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Registers RAMLib.Online.Flat Conditioning RateLoop
variable {n m k p w h v q : ℕ} {G : GraphAlgorithms.Graph n m} {b : Vec n}
    {s : Data 25} {words : Pool n m k} {u : Refinement.Columns}
local notation "R" => logCopies n k
local notation "N" => Discrete.count n m (R) k
local notation "P" => solverBits p 13

def regs := Assembly.scratchRegs.trans (Registers.initial (by decide : 24 ≤ 25))

def threshold (p : ℕ) : ℚ := ((2:ℚ)^(p*48))⁻¹

theorem threshold_eq (p : ℕ) : (threshold p : ℝ) = absolute p := by
  unfold threshold absolute
  push_cast
  rfl

def request (u : Refinement.Columns) (h n m k p : ℕ) :=
  rename regs (Machine.Stream.storeRequest u n m (solverBits p 13) (logCopies n k)
    k (h+25) (threshold p))

def call (u : Refinement.Columns) (q h n m k p : ℕ) : CPU 25 :=
  .seq (request u h n m k p) (Solve.reuse sampler q h n m k)

def time (n m k p : ℕ) := 21*m+14*n+62+Solve.reuseTime n m k (solverBits p 13)

def tickets (G : GraphAlgorithms.Graph n m) (words : Pool n m k) :=
  Discrete.tickets G 1 (fun _ => one_pos) (logCopies_pos n k) (k := k) words

def kept (i : Fin 25) := persistent i ∨ i = 23 ∨ i = 24

structure Returned (h w : ℕ) (s z : Data 25) (y : Vec n) : Prop where
  vector : ∃ j, z.regs (sampler 3) = .inl j ∧ h+25 ≤ j ∧ j+(n+2) ≤ h+25+2^w ∧
    ∀ i, z.mem (j+1+i.val) = .inr (y i)
  frame : ∀ j, j < h ∨ h+25+2^w ≤ j → z.mem j = s.mem j
  regs : ∀ i, kept i → z.regs i = s.regs i

theorem call_spec (hn : 0 < n) (hw : Machine.Stream.Wide n m (R) (P) k w)
    (room : h+25+2^w ≤ 2^v) (input : u.Stored (Machine.systemInput G 1 b (P)) (view regs s))
    (before : u.Before n m h) (data : ∀ i, s.mem (q+i.val) = .inl (words i).val)
    (safe : q+(N) ≤ h)
    (valid : WalkCall.Reusable G p 13 k (tickets G words))
    (norm : Spectral.dot (List.finRange n) b b ≤ ((2:ℝ)^(p*13))^2) :
    ∃ z, Cslib.GenericRAM.ExecWithin v (call u q h n m k p) s z (time n m k p) ∧
      Returned h w s z (Numerical.resolve G p w (tickets G words) b) := by
  have wide : w ≤ v := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left ..).trans room)
  have fits : Machine.Stream.frontSize n m < 2^w :=
    Machine.Stream.front_fits (Machine.systemInput G 1 b (P)) hn hw
  have lo : u.Before n m (h+25) := by obtain ⟨a,c,d,e,f⟩ := before; constructor <;> omega
  obtain ⟨x,⟨j,le,go⟩,out,fr,_⟩ := Machine.Stream.storeRequest_spec (r := (R)) (k := k) input lo
    (show Machine.Stream.Wide n m (R) (P) k v from Nat.le_trans hw wide)
    (show h+25+Machine.Stream.frontSize n m < 2^v by omega) (threshold p)
  rw [threshold_eq] at out
  let d := merge regs s x
  have first : Cslib.GenericRAM.ExecWithin v (request u h n m k p) s d (21*m+14*n+62) :=
    ⟨_,le,Registers.exec regs go⟩
  obtain ⟨y,accepted,_⟩ := valid.2.run (fun _ => one_pos) (logCopies_pos n k) b norm
    (Machine.Stream.width_limits hw).1
  obtain ⟨z,run,ret⟩ := Solve.reuse_spec (a := sampler) (s := d) (G := G) (b := b) (d := 1)
    (words := words) (τ := absolute p) (q := q) (fun _ => one_pos) hn hw room out
    (fun i => (fr (q+i.val) (.inl (by omega))).trans (data i)) safe valid.1 accepted
  have eq : Numerical.resolve G p w (tickets G words) b = y := by
    unfold Numerical.resolve checkedLimit
    rw [accepted,Option.getD_some]
  rw [eq]
  refine ⟨z,first.seq run,ret.vector,?_,?_⟩
  · intro j hj
    apply (ret.frame j hj).trans
    apply fr
    change j < h+25 ∨ h+25+Machine.Stream.frontSize n m ≤ j
    omega
  intro i hi
  have fixed : ∀ j, kept j → ∀ l, sampler l ≠ j := by unfold kept persistent; decide
  exact (ret.regs i (fixed i hi)).trans
    (Frame.saved first i (by rcases hi with (rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> rfl))

end UniformCut.RAM.Walk

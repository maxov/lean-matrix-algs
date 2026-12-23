import Algorithms.Laplacian.Resistance.Request
import Computation.Random.Online.Space

/-! Compile a graph program indexed by its four measured dimensions.
The caller sees the original return value, memory and private registers.
The one-time dimension scan takes fifteen steps. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open RAMLib.Parameters (Linked time one_le_time)
open Cslib.GenericRAM.Algebraic
variable {n m r w i : ℕ} {family : Dimensions → Flat.Block 32}

/-- Maximum normalized edge weight rounded up, with a floor of one. -/
def spread (G : Graph n m) : ℕ :=
  max 1 (Finset.univ.sup (fun e => ⌈G.weight e / G.unitWeight⌉₊))

theorem spread_bound (G : Graph n m) (e) :
    G.weight e ≤ spread G * G.unitWeight := by
  apply (div_le_iff₀ G.unitWeight_pos).mp
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  exact (Finset.le_sup (f := fun i => ⌈G.weight i / G.unitWeight⌉₊)
    (Finset.mem_univ e)).trans (le_max_right ..)

/-- The low register bank and shared memory implement the abstract exit. -/
def observe (le : 32 ≤ r) (P : Exit 32 → Prop) (x : Exit r) :=
  P (x.1,Registers.view (Registers.initial le) x.2)

def execute (code : Program r) (wide : 2^1 < 2^w) (T : ℕ)
    (G : Graph n m) (K Y : ℕ) :=
  Online.run (step (Source.coin w wide) code) T (0,initialState r (request G K Y))

def Checked (code : Program r) (w T : ℕ)
    (G : Graph n m) (K Y : ℕ) (P : Exit r → Prop) (δ : ℝ) :=
  ∃ wide : 2^1 < 2^w,
    code.length ≤ 2^w ∧ InputFits w (request G K Y) ∧
    Workspace (Source.coin w wide) code (0,initialState r (request G K Y)) T (T+9) ∧
    Cslib.OracleComp.QueriesSatisfy (· = 1) (execute code wide T G K Y) ∧
    (∀ z ∈ (Meter.record (execute code wide T G K Y) 0).support, z.2 ≤ T/10) ∧
    (∀ z ∈ (execute code wide T G K Y).support, z.time ≤ T) ∧
    (execute code wide T G K Y).expectReal (fun a => a.result.elim 1
      (fun y => Random.miss (P y))) ≤ δ

def Correct (le : 32 ≤ r) (code : Program r) (w T : ℕ)
    (G : Graph n m) (K Y : ℕ) (P : Exit 32 → Prop) (δ : ℝ) :=
  Checked code w T G K Y (observe le P) δ

structure Driver (r : ℕ) where
  room : 56 ≤ r
  body : Flat.Block r

namespace Driver
variable (D : Driver r) (d : Dimensions) (G : Graph d.n d.m)
    (ret : Fin 32) (P : Exit 32 → Prop) (fuel : ℕ)

include D in
theorem enough : 32 ≤ r := le_trans (by decide) D.room

def code : Flat.Block r := .seq (.cpu (measure D.room)) D.body
def out := Registers.initial D.enough ret
def list := D.code.program (D.out ret)

def Compiled (family : Dimensions → Flat.Block 32) (i : ℕ) :=
  ∀ (d : Dimensions) (s : Source), Parameters.width d.size i ≤ s.width →
    Sim s (Linked Dimensions.bank d D.enough) (family d) D.body (time d.size i) (time d.size i)

theorem compile (uniform : Parameters.Uniform Dimensions.bank family) :
    ∃ r i, ∃ D : Driver r, D.Compiled family i := by
  obtain ⟨i,build⟩ := uniform
  obtain ⟨body,sim⟩ := build (56+i) (by omega)
  exact ⟨_,i,⟨by omega,body⟩,sim⟩

def clock (i fuel : ℕ) := 15+(time d.size i*fuel+time d.size i)

theorem link (sim : D.Compiled family i) (hn : d.n < 2^w)
    (hk : d.K < 2^w) (hy : d.Y < 2^w) (cap : COO.width d.m+2 < 2^w)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : D.code.size < 2^w) (two : 2^1 < 2^w) :
    let s := Source.coin w two
    let xs := request G d.K d.Y
    (Trial.check D.code (D.out ret) (observe D.enough P) 0).risk s (clock d i fuel)
      (0,initialState r xs) ≤
    (Trial.check (family d) ret P 0).risk s fuel (0,initialState 32 xs) := by
  let s := Source.coin w two
  let old := Trial.check (family d) ret P 0
  let new := Trial.check D.code (D.out ret) (observe D.enough P) 0
  have src : Placed s old.code 0 (family d) := Placed.top _ _ srcFit
  have dst : Placed s new.code 0 D.code := Placed.top _ _ fit
  obtain ⟨y,setup,rel⟩ := measure_spec d G D.room hn hk hy cap
  have path := dst.left.cpu setup
  have size : Cslib.Program.Code.size (measure D.room) = 15 := by
    rw [measure,Registers.size]
    rfl
  rw [size] at path
  have dest : Placed s new.code 15 D.body := by simpa only [Flat.Block.size,size,zero_add] using dst.right
  change new.risk s _ _ ≤ old.risk s _ _
  rw [Trial.path _ path (show 15 ≤ clock d i fuel by unfold clock; omega)]
  apply sim d s wide src dest (H := fuel) (B := 0) one_le_time le_rfl
    _ _ y rel _ le_rfl _ (by simp only [clock,zero_add]; omega)
  intro a b h j _ l lt
  rw [zero_add,show 15+D.body.size = D.code.size by simp [code,Flat.Block.size,size]]
  apply Trial.continue_check srcFit
  intro pos valid good
  have eq : b.regs (D.out ret) = a.regs ret := by rw [← h.data]; rfl
  have ans : observe D.enough P (b.regs (D.out ret),b) := by
    rw [eq]
    simp only [observe,h.data]
    exact good
  have enough := (Nat.mul_pos (one_le_time (n := d.size) (k := i)) pos).trans_le lt
  rw [Trial.halt _ (D.code.halt (D.out ret) fit (eq.symm ▸ valid)) enough]
  simp [new,Trial.check,ans]

theorem correct {δ : ℝ} (sim : D.Compiled family i)
    (hn : d.n < 2^w) (hk : d.K < 2^w) (hy : d.Y < 2^w) (cap : COO.width d.m+2 < 2^w)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : D.code.size < 2^w) (two : 2^1 < 2^w)
    (reference : (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
      (0,initialState 32 (request G d.K d.Y)) ≤ δ) :
    Correct D.enough (D.list ret) w (clock d i fuel) G d.K d.Y P δ := by
  let S := Source.coin w two
  let start := (0,initialState r (request G d.K d.Y))
  let T := clock d i fuel
  have risk := (D.link d G ret P fuel sim hn hk hy cap srcFit wide fit two).trans reference
  rw [Trial.check_zero] at risk
  refine ⟨two,?_,request_fits G hn hk hy cap,workspace ..,
    allowed (step S (D.list ret)) T start,?_,?_,risk⟩
  · simpa [list,Flat.Block.program] using Nat.succ_le_of_lt fit
  · intro z hz
    exact (queries S (D.list ret) start T z hz).trans (by change T/10*1 ≤ T/10; simp)
  intro z hz
  exact (within (step S (D.list ret)) T start z hz).1

end Driver
end GraphAlgorithms.Graph.Resistance.Request

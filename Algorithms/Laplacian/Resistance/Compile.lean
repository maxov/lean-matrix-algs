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

def executeOn (code : Program r) (wide : 2^1 < 2^w) (T : ℕ) (xs : Cells) :=
  Online.run (step (Source.coin w wide) code) T (0,initialState r xs)

def CheckedOn (code : Program r) (w T : ℕ) (xs : Cells) (P : Exit r → Prop) (δ : ℝ) :=
  ∃ wide : 2^1 < 2^w,
    code.length ≤ 2^w ∧ InputFits w xs ∧
    Workspace (Source.coin w wide) code (0,initialState r xs) T (T+9) ∧
    Cslib.OracleComp.QueriesSatisfy (· = 1) (executeOn code wide T xs) ∧
    (∀ z ∈ (Meter.record (executeOn code wide T xs) 0).support, z.2 ≤ T/10) ∧
    (∀ z ∈ (executeOn code wide T xs).support, z.time ≤ T) ∧
    (executeOn code wide T xs).expectReal (fun a => a.result.elim 1
      (fun y => Random.miss (P y))) ≤ δ

theorem CheckedOn.mono {code : Program r} {T : ℕ} {xs : Cells} {P Q : Exit r → Prop} {δ η : ℝ}
    (ok : CheckedOn code w T xs P δ) (impl : ∀ x, P x → Q x) (le : δ ≤ η) :
    CheckedOn code w T xs Q η := by
  obtain ⟨wide,size,fit,space,bits,calls,time,event⟩ := ok
  refine ⟨wide,size,fit,space,bits,calls,time,
    (Cslib.ProbComp.expectReal_mono_on_support ?_).trans (event.trans le)⟩
  intro z _
  cases z.result with
  | none => exact le_rfl
  | some x =>
    simp only [Option.elim_some,Random.miss]
    split_ifs <;> norm_num
    rename_i bad valid
    exact bad (impl x valid)

def execute (code : Program r) (wide : 2^1 < 2^w) (T : ℕ) (G : Graph n m) (K Y : ℕ) :=
  executeOn code wide T (request G K Y)

def Checked (code : Program r) (w T : ℕ)
    (G : Graph n m) (K Y : ℕ) (P : Exit r → Prop) (δ : ℝ) :=
  CheckedOn code w T (request G K Y) P δ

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

def CompiledWith (family : Dimensions → Flat.Block 32) (i : ℕ)
    (slow extra : Dimensions → ℕ) :=
  ∀ (d : Dimensions) (s : Source), Parameters.width d.size i ≤ s.width →
    Sim s (Linked Dimensions.bank d D.enough) (family d) D.body (slow d) (extra d)

def Compiled (family : Dimensions → Flat.Block 32) (i : ℕ) :=
  D.CompiledWith family i (fun d => time d.size i) (fun d => time d.size i)

def Cached (family : Dimensions → Flat.Block 32) (i count : ℕ) :=
  D.CompiledWith family i (fun _ => 1) (fun d => count*time d.size i)

theorem compile (uniform : Parameters.Uniform Dimensions.bank family) :
    ∃ r i, ∃ D : Driver r, D.Compiled family i := by
  obtain ⟨i,build⟩ := uniform
  obtain ⟨body,sim⟩ := build (56+i) (by omega)
  exact ⟨_,i,⟨by omega,body⟩,sim⟩

def runtime (i fuel setup : ℕ) := setup+(time d.size i*fuel+time d.size i)

def clock (i fuel : ℕ) := 15+(time d.size i*fuel+time d.size i)

def withSetup (init : CPU r) : Flat.Block r := .seq (.cpu init) D.body

def cachedTime (i count fuel setup : ℕ) := setup+(fuel+count*time d.size i)

variable {slow extra : Dimensions → ℕ}

theorem linkFromWith {init : CPU r} {setup : ℕ} {xs : Cells}
    (sim : D.CompiledWith family i slow extra) (positive : 1 ≤ slow d)
    (ready : ∃ y, Cslib.GenericRAM.Exec w init (initialState r xs) y setup ∧
      Linked Dimensions.bank d D.enough (initialState 32 (request G d.K d.Y)) y)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : (D.withSetup init).size < 2^w) (two : 2^1 < 2^w) :
    let s := Source.coin w two
    (Trial.check (D.withSetup init) (D.out ret) (observe D.enough P) 0).risk s
      (setup+(slow d*fuel+extra d)) (0,initialState r xs) ≤
    (Trial.check (family d) ret P 0).risk s fuel (0,initialState 32 (request G d.K d.Y)) := by
  let s := Source.coin w two
  let old := Trial.check (family d) ret P 0
  let new := Trial.check (D.withSetup init) (D.out ret) (observe D.enough P) 0
  have src : Placed s old.code 0 (family d) := Placed.top _ _ srcFit
  have dst : Placed s new.code 0 (D.withSetup init) := Placed.top _ _ fit
  obtain ⟨y,go,rel⟩ := ready
  have path := dst.left.cpu go
  change new.risk s _ _ ≤ old.risk s _ _
  rw [Trial.path _ path (show setup ≤ setup+(slow d*fuel+extra d) by omega)]
  apply sim d s wide src dst.right (H := fuel) (B := 0) positive le_rfl
    _ _ y rel _ le_rfl _ (by simp only [zero_add]; omega)
  intro a b h j _ l lt
  rw [zero_add,zero_add]
  change new.risk s _ ((D.withSetup init).size,b) ≤ _
  apply Trial.continue_check srcFit
  intro pos valid good
  have eq : b.regs (D.out ret) = a.regs ret := by rw [← h.data]; rfl
  have ans : observe D.enough P (b.regs (D.out ret),b) := by
    rw [eq]
    simp only [observe,h.data]
    exact good
  have enough := (Nat.mul_pos positive pos).trans_le lt
  rw [Trial.halt _ ((D.withSetup init).halt (D.out ret) fit (eq.symm ▸ valid)) enough]
  simp [new,Trial.check,ans]

theorem correctFromWith {δ : ℝ} {init : CPU r} {setup : ℕ} {xs : Cells}
    (sim : D.CompiledWith family i slow extra) (positive : 1 ≤ slow d) (input : InputFits w xs)
    (ready : ∃ y, Cslib.GenericRAM.Exec w init (initialState r xs) y setup ∧
      Linked Dimensions.bank d D.enough (initialState 32 (request G d.K d.Y)) y)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : (D.withSetup init).size < 2^w) (two : 2^1 < 2^w)
    (reference : (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
      (0,initialState 32 (request G d.K d.Y)) ≤ δ) :
    CheckedOn ((D.withSetup init).program (D.out ret)) w (setup+(slow d*fuel+extra d)) xs
      (observe D.enough P) δ := by
  let S := Source.coin w two
  let start := (0,initialState r xs)
  let T := setup+(slow d*fuel+extra d)
  let c := (D.withSetup init).program (D.out ret)
  have risk := (D.linkFromWith d G ret P fuel sim positive ready srcFit wide fit two).trans reference
  rw [Trial.check_zero] at risk
  refine ⟨two,?_,input,workspace ..,allowed (step S c) T start,?_,?_,risk⟩
  · simpa [Flat.Block.program] using Nat.succ_le_of_lt fit
  · intro z hz
    exact (queries S c start T z hz).trans (by change T/10*1 ≤ T/10; simp)
  intro z hz
  exact (within (step S c) T start z hz).1

theorem correctFrom {δ : ℝ} {init : CPU r} {setup : ℕ} {xs : Cells}
    (sim : D.Compiled family i) (input : InputFits w xs)
    (ready : ∃ y, Cslib.GenericRAM.Exec w init (initialState r xs) y setup ∧
      Linked Dimensions.bank d D.enough (initialState 32 (request G d.K d.Y)) y)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : (D.withSetup init).size < 2^w) (two : 2^1 < 2^w)
    (reference : (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
      (0,initialState 32 (request G d.K d.Y)) ≤ δ) :
    CheckedOn ((D.withSetup init).program (D.out ret)) w (runtime d i fuel setup) xs
      (observe D.enough P) δ := by
  exact D.correctFromWith d G ret P fuel sim one_le_time input ready srcFit wide fit two reference

theorem correctFromCached {count : ℕ} {δ : ℝ} {init : CPU r} {setup : ℕ} {xs : Cells}
    (sim : D.Cached family i count) (input : InputFits w xs)
    (ready : ∃ y, Cslib.GenericRAM.Exec w init (initialState r xs) y setup ∧
      Linked Dimensions.bank d D.enough (initialState 32 (request G d.K d.Y)) y)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : (D.withSetup init).size < 2^w) (two : 2^1 < 2^w)
    (reference : (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
      (0,initialState 32 (request G d.K d.Y)) ≤ δ) :
    CheckedOn ((D.withSetup init).program (D.out ret)) w (cachedTime d i count fuel setup) xs
      (observe D.enough P) δ := by
  have ok := D.correctFromWith d G ret P fuel sim le_rfl input ready srcFit wide fit two reference
  simpa only [cachedTime,one_mul] using ok

theorem correct {δ : ℝ} (sim : D.Compiled family i)
    (hn : d.n < 2^w) (hk : d.K < 2^w) (hy : d.Y < 2^w) (cap : COO.width d.m+2 < 2^w)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : D.code.size < 2^w) (two : 2^1 < 2^w)
    (reference : (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
      (0,initialState 32 (request G d.K d.Y)) ≤ δ) :
    Correct D.enough (D.list ret) w (clock d i fuel) G d.K d.Y P δ := by
  exact D.correctFrom d G ret P fuel sim (request_fits G hn hk hy cap)
    (measure_spec d G D.room hn hk hy cap) srcFit wide fit two reference

theorem correctCached {count : ℕ} {δ : ℝ} (sim : D.Cached family i count)
    (hn : d.n < 2^w) (hk : d.K < 2^w) (hy : d.Y < 2^w) (cap : COO.width d.m+2 < 2^w)
    (srcFit : (family d).size < 2^w) (wide : Parameters.width d.size i ≤ w)
    (fit : D.code.size < 2^w) (two : 2^1 < 2^w)
    (reference : (Trial.check (family d) ret P 0).risk (Source.coin w two) fuel
      (0,initialState 32 (request G d.K d.Y)) ≤ δ) :
    Correct D.enough (D.list ret) w (cachedTime d i count fuel 15) G d.K d.Y P δ := by
  exact D.correctFromCached d G ret P fuel sim (request_fits G hn hk hy cap)
    (measure_spec d G D.room hn hk hy cap) srcFit wide fit two reference

end Driver
end GraphAlgorithms.Graph.Resistance.Request

import Algorithms.Laplacian.Sparsification.Program

/-! One flat program for every graph and accuracy. The translation keeps
memory shared, loads the parameter bank once, and returns the actual graph
address. The deadline includes all compiled parameter arithmetic. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open RAMLib.Parameters (Linked time width one_le_time)
open Cslib.GenericRAM.Algebraic
variable {n m k i r w : ℕ} {ε W : ℝ}

structure Driver (r : ℕ) where
  room : 56 ≤ r
  body : Flat.Block r

namespace Driver
variable (P : Driver r) (d : Dimensions) (G : Graph d.n d.m)

include P in
theorem enough : 32 ≤ r := le_trans (by decide) P.room

def code : Flat.Block r := .seq (.cpu (measure P.room)) P.body
def out := Registers.initial P.enough 21
def list := P.code.program P.out

def Compiled (i : ℕ) := ∀ (d : Dimensions) (s : Source), width d.size i ≤ s.width →
  Sim s (Linked Dimensions.bank d P.enough) d.body P.body (time d.size i) (time d.size i)

theorem compile : ∃ r i, ∃ P : Driver r, P.Compiled i := by
  obtain ⟨i,build⟩ := Dimensions.uniform
  obtain ⟨body,sim⟩ := build (56+i) (by omega)
  exact ⟨_,i,⟨by omega,body⟩,sim⟩

def clock (i : ℕ) (W : ℝ) := 15+(time d.size i*d.fuel W+time d.size i)

theorem link (sim : P.Compiled i) (space : d.Space w W)
    (wide : width d.size i ≤ w) (fit : P.code.size < 2^w) (two : 2^1 < 2^w) :
    let s := Source.coin w two
    let xs := request G d.K d.Y
    (Trial.check P.code P.out (Answer G d.requested w ε) 0).risk s (clock d i W)
      (0,initialState r xs) ≤
    (Trial.check d.body 21 (Answer G d.requested w ε) 0).risk s (d.fuel W)
      (0,initialState 32 xs) := by
  let s := Source.coin w two
  let old := Trial.check d.body 21 (Answer G d.requested w ε) 0
  let new := Trial.check P.code P.out (Answer G d.requested w ε) 0
  have src : Placed s old.code 0 d.body := Placed.top _ _ space.code
  have dst : Placed s new.code 0 P.code := Placed.top _ _ fit
  obtain ⟨_,hn,cap,_⟩ := space.small
  obtain ⟨y,setup,rel⟩ := measure_spec d G P.room hn space.confidence space.accuracy cap
  have path := dst.left.cpu setup
  have size : Cslib.Program.Code.size (measure P.room) = 15 := by
    rw [measure,Registers.size]
    rfl
  rw [size] at path
  have dest : Placed s new.code 15 P.body := by simpa only [Flat.Block.size,size,zero_add] using dst.right
  change new.risk s _ _ ≤ old.risk s _ _
  rw [Trial.path _ path (show 15 ≤ clock d i W by unfold clock; omega)]
  apply sim d s wide src dest (H := d.fuel W) (B := 0) one_le_time le_rfl
    _ _ y rel _ le_rfl _ (by simp only [clock,zero_add]; omega)
  intro a b h j _ l lt
  rw [zero_add,show 15+P.body.size = P.code.size by simp [code,Flat.Block.size,size]]
  apply Trial.continue_check space.code
  intro pos valid good
  have ret : b.regs P.out = a.regs 21 := by rw [← h.data]; rfl
  have ans : Answer G d.requested w ε (b.regs P.out,b) := by
    rw [ret]
    rw [← h.data] at good ⊢
    exact good
  have enough := (Nat.mul_pos (one_le_time (n := d.size) (k := i)) pos).trans_le lt
  rw [Trial.halt _ (P.code.halt P.out fit (ret.symm ▸ valid)) enough]
  simp [new,Trial.check,ans]

end Driver

variable {K Y T : ℕ}

def execute (code : Flat.Program r) (wide : 2^1 < 2^w) (T : ℕ)
    (G : Graph n m) (K Y : ℕ) :=
  Online.run (step (Source.coin w wide) code) T (0,initialState r (request G K Y))

def Correct (code : Flat.Program r) (w T : ℕ) (G : Graph n m) (K Y : ℕ) (ε : ℝ) :=
  ∃ wide : 2^1 < 2^w,
    code.length ≤ 2^w ∧ InputFits w (request G K Y) ∧
    Workspace (Source.coin w wide) code (0,initialState r (request G K Y)) T (T+9) ∧
    Cslib.OracleComp.QueriesSatisfy (· = 1) (execute code wide T G K Y) ∧
    (∀ z ∈ (Meter.record (execute code wide T G K Y) 0).support, z.2 ≤ T/10) ∧
    (∀ z ∈ (execute code wide T G K Y).support, z.time ≤ T) ∧
    (execute code wide T G K Y).expectReal (fun a => a.result.elim 1
      (fun y => Random.miss (Answer G (draws n m K Y) w ε y))) ≤ 7 / K

theorem Driver.correct (P : Driver r) (compiled : P.Compiled i)
    (d : Dimensions) (G : Graph d.n d.m) (space : d.Space w W)
    (wide : width d.size i ≤ w) (fit : P.code.size < 2^w) (h : G.PositiveConnected)
    (hn : 1 < d.n) (hk : 0 < d.K) (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ d.Y)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) :
    Correct P.list w (Driver.clock d i W) G d.K d.Y ε := by
  obtain ⟨two,vertices,cap,_⟩ := space.small
  let S := Source.coin w two
  let start := (0,initialState r (request G d.K d.Y))
  let fuel := Driver.clock d i W
  have risk := (P.link d G compiled space wide fit two).trans
    (d.reference G space h hn hk he small inv ratio two)
  rw [Trial.check_zero] at risk
  refine ⟨two,?_,request_fits G vertices space.confidence space.accuracy cap,workspace ..,
    allowed (step S P.list) fuel start,?_,?_,risk⟩
  · simpa [Driver.list,Flat.Block.program] using Nat.succ_le_of_lt fit
  · intro z hz
    exact (queries S P.list start fuel z hz).trans (by change fuel/10*1 ≤ fuel/10; simp)
  intro z hz
  exact (within (step S P.list) fuel start z hz).1

end GraphAlgorithms.Graph.Sparsification.Machine

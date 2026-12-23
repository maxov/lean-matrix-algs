import Algorithms.Matrix.JohnsonLindenstrauss.Batch
import Computation.Random.Online.Pack
import Computation.Random.Online.Footprint
import Computation.Random.Online.Requests
import Computation.Parameters.Online

/-!
# One fixed online Johnson–Lindenstrauss program

Read the row-major input and target dimension, compute the sign buffer's
location and length, fill it with independent one-bit draws, then replace
the bits by signs and multiply. Inputs contain no random tape or sampler
arguments. A single halt returns the unnormalised projected point cloud.
-/
noncomputable section
namespace MatrixAlgorithms.JL.Batch.Fixed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open RAMLib.Online MatrixAlgorithms.Kernel
variable {m n k w : ℕ} {s d : D} {A : Dense.Mat m n} {wide : 2^1 < 2^w}

private def slots : Fin 6 ↪ Reg :=
  ⟨![3,2,4,1,8,10], by
    change ∀ ⦃a b : Fin 6⦄, (![3,2,4,1,8,10] : Fin 6 → Reg) a =
      (![3,2,4,1,8,10] : Fin 6 → Reg) b → a = b
    decide⟩

def setup : Block :=
  .seq Batch.locate <| .seq (.op (.const 3 (.word 3))) <|
  .seq (.op (.alu .wordAdd 4 ![4,3])) (.op (.const 3 (.word 0)))

def fromSetup (pre : Block) := Buffer.pipeline pre slots Batch.program

def code := fromSetup setup

def list := code.program 16

theorem uniform {α : Type} {p : ℕ} (ctx : Parameters.Context α p) :
    Parameters.Uniform ctx (fun _ => code) := .fixed _

def suffixTime (m n k : ℕ) := 20*(m*k*n) + 4*(m*k) + 10*(n*k) + 51

def time (m n k : ℕ) := 20*(m*k*n) + 4*(m*k) + 25*(n*k) + 67

theorem time_eq :
    time m n k = Buffer.deadline (Source.coin w wide) 13 (n*k) (suffixTime m n k) := by
  change time m n k = 13+(15*(n*k)+2+(suffixTime m n k+1))
  unfold time suffixTime
  omega

theorem fits (hw : width m n k ≤ w) : code.size < 2^w :=
  lt_of_lt_of_le (by decide : code.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1)

structure Ready (w : ℕ) (wide : 2^1 < 2^w) (A : Dense.Mat m n) (k : ℕ) (s : D) : Prop where
  args : Buffer.Input (Source.coin w wide) slots (base m n) (n*k) s
  zero : s.regs 0 = .inl 0
  data : OutputsSlice s.mem 0 (front A k)

theorem setup_spec (hw : width m n k ≤ w) (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (front A k)) :
    ∃ t, Exec w setup s t 13 ∧ Ready w wide A k t := by
  have cap := (space_of_width hw).2
  obtain ⟨a,go,h,pos,_,_,_,z,_,mem⟩ := locate_spec zero input (by omega : n < 2^w)
    (by omega) (by omega)
  unfold last base at cap
  refine ⟨_,thenDo 3 go <| thenDo 2 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 1 (exec_wordAdd (u := 3+m*n) (v := 3) (by exact pos) rfl (by omega))
      (exec_word (Nat.two_pow_pos w)),⟨⟨?_,rfl,h.len,rfl,h.one⟩,z,?_⟩⟩
  · change 3+m*n+3+n*k < 2^w
    omega
  exact fun i hi => (congrFun mem _).trans (input i hi)

def Output (w : ℕ) (Y : Dense.Mat m k) (e : Flat.Exit 24) :=
  e.1 = e.2.regs 16 ∧ slice 16 Dense.tableEnc w ⟨m,k,Y⟩ e.2

def scratch (m n k : ℕ) := Finset.Ico (3+m*n) (last m n k)

/-- The suffix computes and returns the product for every possible table. -/
theorem Ready.process (h : Ready w wide A k s) (hw : width m n k ≤ w)
    (t : Words.Buffer (n*k) 1)
    (hz : Buffer.Prefix (Source.coin w wide) slots (base m n) s (n*k) t d) :
    ∃ u, ExecWithin w Batch.program d u (suffixTime m n k) ∧
      real.validMove w (u.regs 16) = true ∧
      Output w (A * matrix (signLayout n k t)) (u.regs 16,u) ∧
      WritesIn w Batch.program d ↑(scratch m n k) := by
  have keep : d.regs 0 = .inl 0 :=
    (hz.reg 0 (by decide) (by decide) (by decide)).trans h.zero
  have data : OutputsSlice d.mem 0 (front A k) := by
    intro i hi
    have le := hi.trans_le (front_length A k)
    exact (hz.frame _ (.inl (by omega))).trans (h.data i hi)
  have bits : BitsAt d (base m n) (signLayout n k t) := by
    intro i j
    let a := finProdFinEquiv (i,j)
    rw [show base m n+i.val*k+j.val = base m n+a.val by
      change _ = base m n+(j.val+k*i.val)
      ring, hz.cells a a.isLt,signLayout_toNat]
  have cap := (space_of_width hw).2
  obtain ⟨a,init,ready,first⟩ := prepare_spec keep data bits (by omega : m < 2^w)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u,run,out,_,second⟩ := Dense.Product.compute_writes ready
  refine ⟨_,(init.within.seq run).mono ?_,?_,⟨rfl,out⟩,?_⟩
  · change _ + (4*(m*k)+m*k*n*20+32) ≤ suffixTime m n k
    unfold suffixTime
    omega
  · obtain ⟨p,eq,fit,_⟩ := out
    rw [eq]
    exact decide_eq_true fit
  apply (WritesIn.seq init.within first second).mono
  intro i hi
  change i ∈ Set.Ico (3+m*n) (3+m*n+(3+n*k)) ∪
    Set.Ico (base m n+n*k) (base m n+n*k+(3+m*k)) at hi
  simp only [scratch,last,base,Set.mem_union,Set.mem_Ico,Finset.mem_coe,Finset.mem_Ico] at hi ⊢
  omega

variable {pre : Block} {U : ℕ}

def ProductLaw (src : Source) (prog : Flat.Program 24) (x : D)
    (A : Dense.Mat m n) (k T : ℕ) :=
  Contract (Flat.step src prog) (0,x) Random.mean
    (fun σ : Fin n → Fin k → Bool => Output src.width (A * matrix σ)) T (n*k) T 0

/-- The law of the returned table, with no timeout loss. The prefix
can include a deterministic computation of k from other inputs. -/
theorem Ready.contract (h : Ready w wide A k d) (hw : width m n k ≤ w)
    (exec : ExecWithin w pre s d U) (fit : (fromSetup pre).size < 2^w) :
    ProductLaw (Source.coin w wide) ((fromSetup pre).program 16) s A k
      (Buffer.deadline (Source.coin w wide) U (n*k) (suffixTime m n k)) := by
  let src := Source.coin w wide
  have place := (Flat.Placed.top (s := src) (fromSetup pre) 16 fit).right
  rw [zero_add] at place
  refine ⟨Random.mean_const _,fun v H f nn ok => ?_⟩
  let T := suffixTime m n k
  have use := Buffer.after_bound (v := v) (H := H) (T := T+1) (out := 16) (d := Batch.program)
    (signLayout n k) exec h.args fit (fun σ => v.pay T 0 + (v.pay 1 0 + f σ)) (by
      intro t z hz
      obtain ⟨u,run,valid,output,_⟩ := h.process hw t hz
      apply Bound.cpu place run
      have stop := (fromSetup pre).halt (s := src) 16 fit valid
      exact Bound.halt stop (nn _) (ok _ _ output))
  rw [Random.mean_add,Random.mean_const,Random.mean_add,Random.mean_const,
    ← add_assoc (v.pay _ _),← Score.pay_add,← add_assoc (v.pay _ _),← Score.pay_add] at use
  unfold Buffer.deadline
  simpa only [fromSetup, T, zero_mul,add_zero,Nat.add_assoc,add_comm (Random.mean f)] using use

def AccurateOutput (w : ℕ) (A : Dense.Mat m n) (k : ℕ) (ε : ℝ) (e : Flat.Exit 24) :=
  ∃ Y : Dense.Mat m k, Output w Y e ∧ Accurate A Y ε

/-- A single code list, initialized from raw cells. Every reachable prefix
is covered by the workspace guarantee, including the private source. -/
def Verified (prog : Flat.Program 24) (xs : Cells) (w T : ℕ) (A : Dense.Mat m n)
    (k : ℕ) (ε δ : ℝ) :=
  InputFits w xs ∧ prog.length ≤ 2^w ∧
    ∃ wide : 2^1 < 2^w,
    let src := Source.coin w wide
    let start := (0,initial xs)
    let z := Online.run (Flat.step src prog) T start
    ProductLaw src prog start.2 A k T ∧
    Online.QueryLimit (Flat.step src prog) start (n*k) ∧
    (∀ clock, Workspace src prog start clock (n*k+m*k+15)) ∧
    Cslib.OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ ↑(n*k : ℕ) ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (AccurateOutput w A k ε y))) ≤ δ

variable {ε δ : ℝ}

theorem Ready.verify {xs : Cells} (h : Ready w wide A k d) (hw : width m n k ≤ w)
    (input : InputFits w xs) (exec : ExecWithin w pre (initial xs) d U)
    (writes : WritesIn w pre (initial xs) ↑(scratch m n k)) (fit : (fromSetup pre).size < 2^w)
    (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ) (hk : rows (m^2) ε δ ≤ k) :
    Verified ((fromSetup pre).program 16) xs w
      (Buffer.deadline (Source.coin w wide) U (n*k) (suffixTime m n k)) A k ε δ := by
  have size : ((fromSetup pre).program 16).length ≤ 2^w := by
    simpa [Flat.Block.program] using Nat.succ_le_of_lt fit
  have law := h.contract hw exec fit
  refine ⟨input,size,wide,law,?_,?_⟩
  · intro t
    have lim := Buffer.pipeline_budget (d := Batch.program) exec h.args fit 16 t
    rw [show (Source.coin w wide).calls = 1 from rfl,one_mul] at lim
    exact lim
  have risk := Batch.law A he small hd hk
  have bound := Contract.coins law (fun σ => Accurate A (A * matrix σ) ε)
    (AccurateOutput w A k ε) risk (fun _ _ out acc => ⟨_,out,acc⟩)
  refine ⟨?_,bound.2⟩
  intro clock
  have size : n*k+m*k+15 = (scratch m n k).card + (Source.coin w wide).cost := by
    change n*k+m*k+15 = (scratch m n k).card + 9
    simp only [scratch, Nat.card_Ico, last, base]
    omega
  rw [size]
  apply Buffer.pipeline_workspace (d := Batch.program) (T := suffixTime m n k)
    (scratch m n k) exec writes h.args _ fit
  · intro t z hz
    obtain ⟨u,run,valid,_,wr⟩ := h.process hw t hz
    exact ⟨u,run,wr,valid⟩
  intro i hi
  simp only [scratch,Finset.mem_Ico,last,base]
  omega

/-- Fixed-code projection with one shared sign matrix. The input is a dense
table immediately followed by the target dimension k. -/
theorem project_all (A : Dense.Mat m n)
    (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ) (hk : rows (m^2) ε δ ≤ k)
    (hw : width m n k ≤ w) :
    Verified list (front A k) w (time m n k) A k ε δ := by
  have wide : 2^1 < 2^w := by
    have cap := (space_of_width hw).2
    unfold last at cap
    omega
  obtain ⟨s,go,h⟩ := setup_spec (wide := wide) (s := initial (front A k)) hw rfl (initial_slice _)
  rw [time_eq (wide := wide)]
  exact h.verify hw (input_fits A hw) go.within (WritesIn.read (by decide)) (fits hw) he small hd hk

end MatrixAlgorithms.JL.Batch.Fixed

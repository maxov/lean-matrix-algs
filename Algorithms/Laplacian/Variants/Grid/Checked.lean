import Algorithms.Laplacian.Variants.Grid.Loaded

/-! A fixed program from the shared input through halt. The input
contains the shifted problem, three grid parameters, a residual threshold
and the compact random words at the workspace's pool address. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic MatrixAlgorithms.SparseFactor
open Radix (layout)
open Refinement (cache number)
noncomputable section
variable {n m r k p w : ℕ} {τ : ℝ} {s : Data real 25} {a : Refinement.Problem}

def readTarget : Code real 25 :=
  .seq (Registers.rename (Registers.initial (by decide : 24 ≤ 25)) (LapMatrix.locate false)) <|
  .seq (.op (.const 0 (.word 0))) <|
  .seq (.op (.const 8 (.word 4))) (loadAt 24 8 4 8)

theorem readTarget_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (target : s.mem (cache a+3) = .inr τ) (fit : cache a+3 < 2^w) :
    ∃ t, Exec w readTarget s t 18 ∧ t.regs 0 = .inl 0 ∧ t.regs 24 = .inr τ ∧ t.mem = s.mem := by
  let f := Registers.initial (by decide : 24 ≤ 25)
  change number a+4 < 2^w at fit
  obtain ⟨u,run,h,_,_,mem⟩ := LapMatrix.locate_spec false (a := a.toRequest)
    (s := Registers.view f s) zero (Refinement.unpack (s := Registers.view f s) a data).1
    (by omega : number a < 2^w)
  obtain ⟨v,loc,eq,_⟩ := Registers.invoke (x := s) (by decide : 24 ≤ 25) run
  have ptr : v.regs 4 = .inl (number a) := by
    change (Registers.view f v).regs 4 = _
    rw [show Registers.view f v = u from eq]
    exact h.ptr.dest
  have keep : v.mem = s.mem := (congrArg Data.mem eq).trans mem
  have cell : v.mem (number a+4) = .inr τ := (congrFun keep _).trans target
  refine ⟨_,loc.seq (thenDo 3 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 2 (exec_word (by omega : 4 < 2^w)) (exec_loadFieldAt
      (a := number a) (i := 4) (by exact ptr) rfl fit (by exact cell))),rfl,rfl,keep⟩

def checkProgram : Code real 25 := .seq readTarget checked
def fuel (n m r k p : ℕ) := 18 + checkedTime n m r k p

def checkedJob (a : Refinement.Problem) (τ : ℝ) (r k : ℕ) : Words.Client 25 :=
  ⟨parameters a r k ++ [.inr τ],checkProgram.program 17,fuel a.n a.m r k a.bits,
    (layout a r).pool,Discrete.count a.n a.m r k,Discrete.bits a.n a.m r k⟩

variable (G : Graph n m) (d b : Vec n) (p : ℕ)

theorem front_before_pool (a : Refinement.Problem) (r k : ℕ) (τ : ℝ) (hn : 0 < a.n) :
    (checkedJob a τ r k).front.length ≤ (layout a r).pool := by
  let x := layout a r
  have eq := x.layout
  have off : x.tickets = cache a+(a.n+1)*((a.m+a.n)*r)+(a.n+1)*((a.m+a.n)*r)+1+1 := rfl
  change (parameters a r k ++ [Sum.inr (α := ℕ) τ]).length ≤ x.pool
  rw [parameters,List.length_append,List.length_append,Refinement.size]
  simp only [List.length_cons,List.length_nil]
  omega

/-- The solver reads only the supplied cells. Previous calls may
leave arbitrary data in the rest of its register and memory file. -/
theorem checked_block {init : Data real 25} {x : ℕ → Fin (Discrete.alphabet n m r k)}
    (pos : ∀ i, 0 < d i) (hr : 0 < r) (hn : 0 < n) (hw : Wide n m r p k w) (τ : ℝ)
    (zero : init.regs 0 = .inl 0)
    (front : OutputsSlice init.mem 0 (checkedJob (systemInput G d b p) τ r k).front)
    (pool : ∀ j, j < Discrete.count n m r k →
      init.mem ((layout (systemInput G d b p) r).pool+j) = .inl (x j).val)
    (good : Discrete.ShiftedGood G d r k (Discrete.path x Fin.succ (Elim.setup G d pos r hr))) :
    let a := systemInput G d b p
    let z := (Discrete.path x Fin.succ (Elim.setup G d pos r hr)).1
    ∃ F : Raw n n, ∃ t j, Represents z F ∧ j+1 ≤ fuel n m r k p ∧
      Exec w checkProgram init t j ∧ slice 17 Refinement.checkedEnc w
        (List.ofFn (Refinement.answer a F),Refinement.verdict a (Refinement.answer a F) τ) t := by
  let a := systemInput G d b p
  have len : (parameters a r k).length = cache a+3 := by
    rw [parameters,List.length_append,Refinement.size]; rfl
  have fit := (Radix.space a r (width_limits hw).2.1).2.2.1
  have sep := front_before_pool a r k τ hn
  change (parameters a r k ++ [Sum.inr (α := ℕ) τ]).length ≤ _ at sep
  rw [List.length_append,len,List.length_singleton] at sep
  have size := (layout a r).layout
  obtain ⟨input,endCell⟩ := splitCells (t := [Sum.inr (α := ℕ) τ])
    (l := parameters a r k) front
  rw [zero_add,len,outputsSlice_cons] at endCell
  have sys := (splitCells (l := Refinement.enc.encode a) (t := [Sum.inl (β := ℝ) r,
    .inl (Discrete.alphabet n m r k),.inl (Discrete.limit n m r k)]) input).1
  obtain ⟨s,read,zero,target,mem⟩ := readTarget_spec (a := a) (s := init) zero sys
    endCell.1 (by omega : cache a+3 < 2^w)
  have tape : raw (layout a r) x (Discrete.limit n m r k)
      (Registers.view (Registers.initial (by decide : 24 ≤ 25)) s) :=
    fun j hj => (congrFun mem _).trans (pool j hj)
  have front' : OutputsSlice s.mem 0 (parameters a r k) := by rw [mem]; exact input
  obtain ⟨t,F,⟨j,le,run⟩,rep,out⟩ := checked_spec (G := G) (b := b)
    pos hr hw zero target front' tape good
  refine ⟨F,_,18+j,rep,?_,read.seq run,out⟩
  unfold fuel
  unfold checkedTime overhead at le ⊢
  omega

theorem checked_run {u : Words.State} (pos : ∀ i, 0 < d i) (hr : 0 < r) (hn : 0 < n)
    (hw : Wide n m r p k w) (τ : ℝ)
    (written : Supplied G b p r k u)
    (good : Discrete.ShiftedGood G d r k
      (Discrete.path (symbols G b p r k u) Fin.succ (Elim.setup G d pos r hr))) :
    let a := systemInput G d b p
    let z := (Discrete.path (symbols G b p r k u) Fin.succ (Elim.setup G d pos r hr)).1
    let c := checkedJob a τ r k
    ∃ F : Raw n n, ∃ j, Represents z F ∧ j ≤ c.fuel ∧
      ExecutesSlice w c.program (c.entry u) (Refinement.checkedEnc.encode
        (List.ofFn (Refinement.answer a F),Refinement.verdict a (Refinement.answer a F) τ)) j := by
  let a := systemInput G d b p
  let front := (checkedJob a τ r k).front
  let init : Data real 25 := Words.shared front u
  have size := front_before_pool a r k τ hn
  have pool (j) (hj : j < Discrete.count n m r k) :
      init.mem ((layout a r).pool+j) = .inl (symbols G b p r k u j).val := by
    unfold symbols
    rw [Random.stream_at _ hj]
    exact Words.buffer_at size written ⟨j,hj⟩
  obtain ⟨F,t,j,rep,le,run,out⟩ := checked_block G d b p (init := init) pos hr hn hw τ rfl
    (Words.front_slice front u) pool good
  have pc : checkProgram.size < 2^12 := by decide
  exact ⟨F,j+1,rep,le,out.halt run (pc.trans_le (pc_bound hw))⟩

/-- The word generator is charged in full. The consumer runs on the
same buffer, including on branches that time out or fail the test. -/
theorem checked_joint (src : Words.Source) (pos : ∀ i, 0 < d i) (hn : 0 < n)
    (hk : 0 < k) (hw : Wide n m (logCopies n k) p k w) (τ : ℝ)
    (ok : Words.Output → Prop)
    (success : ∀ u, let z := outcome G d pos (logCopies_pos n k) u
      Elim.Accurate (system G d) z → ∀ F : Raw n n, Represents z F →
      let a := systemInput G d b p
      ok (Refinement.checkedEnc.encode
        (List.ofFn (Refinement.answer a F),Refinement.verdict a (Refinement.answer a F) τ))) :
    let r := logCopies n k
    (checkedJob (systemInput G d b p) τ r k).Guarantee src w
      (generation src n m r k + fuel n m r k p) (requests src n m r k) (4/(k:ℝ)) ok := by
  let r := logCopies n k
  have hr := logCopies_pos n k
  let event (x : Discrete.Words n m r k (Discrete.alphabet n m r k)) :=
    Discrete.ShiftedGood G d r k (Discrete.path (Random.stream x) Fin.succ (Elim.setup G d pos r hr))
  refine Words.Client.verify (checkedJob (systemInput G d b p) τ r k) src (buffer_fits G b p hw) (width_limits hw).2.2.1
    le_rfl le_rfl event (Discrete.shifted_fast G d pos hr hk le_rfl event (fun _ h => h)) ?_
  intro u h good
  obtain ⟨F,j,rep,le,run⟩ := checked_run G d b p pos hr hn hw τ h good
  let words := Words.words (base G b p r) (Discrete.count n m r k) (Discrete.bits n m r k) u
  have ok' := success (Discrete.tickets G d pos hr (k := k) words)
  dsimp only at ok'
  rw [Discrete.outcome_tickets] at ok'
  exact ⟨_,j,run,le,ok' good.1 F rep⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

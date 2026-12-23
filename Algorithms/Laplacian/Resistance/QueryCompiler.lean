import Algorithms.Laplacian.Resistance.Schedule
import Algorithms.Laplacian.Resistance.Verified
import Computation.Parameters.Cache.Metered

/-! A fixed compiler for the resistance table with the same random-bit
budget as the indexed source program. Compile the argument registers
separately so that both sampling loops retain their exact structure. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence RAMLib Parameters
variable {α : Type} {p : ℕ} {E : Context α p} {h n m r K Y : α → ℕ} {R : α → ℕ → Prop}

theorem online_metered (hh : Word E h) (hn : Word E n) (hm : Word E m) (hr : Word E r)
    (hk : Word E K) (hy : Word E Y)
    (alloc : ∀ x w, R x w → ∃ u, Allocation (n x) (m x) (r x) (K x) (Y x) (h x) u w) :
    Metered E R (fun x => online (h x) (n x) (m x) (r x) (K x) (Y x))
      (fun x => bitCount (n x) (m x) (r x) (K x)) := by
  have copies := logCopies_word hn hk
  have off := Machine.Stream.poolOffset_word hn hm copies
  have first := Metered.generate (R := R) slots ((hh.add (.const 24)).add off)
    (Discrete.count_word hn hm copies hk) (Discrete.bits_word hn hm copies hk)
    (fun x w valid => (alloc x w valid).choose_spec.ticketSpace)
  have second := Metered.generate (R := R) slots (tapeBase_word hm) (hr.mul hm) (.const 1)
    (fun x w valid => (alloc x w valid).choose_spec.signSpace)
  exact (first.seq (second.seq (.cpu (process_template hh hn hm hk hy)))).congr
    (fun x => by simp only [bitCount,Machine.Stream.queries,one_mul,Nat.add_zero])

end GraphAlgorithms.Graph.Resistance

namespace GraphAlgorithms.Graph.Resistance.Request
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence RAMLib Parameters
open Online Online.Flat
open Cslib.GenericRAM.Algebraic
variable {r i w u : ℕ}

namespace Driver
variable {R : Dimensions → ℕ → Prop} {N : Dimensions → ℕ}
  {family : Dimensions → Flat.Block 32}

def Requests (D : Driver r) (R : Dimensions → ℕ → Prop) (N : Dimensions → ℕ) (i : ℕ) :=
  ∀ (d : Dimensions) (w : ℕ) (two : 2^1 < 2^w), Parameters.width d.size i ≤ w → R d w →
    Metered.Requests Dimensions.bank d D.enough (Source.coin w two) D.body (N d)

/-- Cache the template literals once. Both preprocessing and any
deterministic loader are included in the all-clock bit bound. -/
theorem compileMetered (h : Metered Dimensions.bank R family N) :
    ∃ i literals, ∃ D : Driver (56+literals+i), D.Cached family i literals ∧ D.Requests R N i := by
  obtain ⟨n,k,build⟩ := h.compile
  obtain ⟨c,ok⟩ := build (56+n+k) (by omega)
  exact ⟨k,n,⟨by omega,c⟩,fun d s wide => (ok d s wide).1,
    fun d w two wide => (ok d (Source.coin w two) wide).2 w two rfl⟩

end Driver

namespace Dimensions
variable (d : Dimensions)

def factorBase := batchEnd d.n d.m d.count
def ticketsArgs := WordTable.args slots (poolStart d.factorBase d.n d.m d.K)
  (Discrete.count d.n d.m (logCopies d.n d.K) d.K)
  (Discrete.bits d.n d.m (logCopies d.n d.K) d.K)
def signsArgs := WordTable.args slots (tapeBase d.m) (d.count*d.m) 1
def solve := process d.factorBase d.n d.m d.K d.Y

theorem templates : Template bank ticketsArgs ∧ Template bank signsArgs ∧ Template bank solve := by
  obtain ⟨hn,hm,hk,hy⟩ := args
  have copies := logCopies_word hn hk
  have off := Machine.Stream.poolOffset_word hn hm copies
  have base := batchEnd_word hn hm count_word
  exact ⟨Generator.template slots ((base.add (.const 24)).add off)
      (Discrete.count_word hn hm copies hk) (Discrete.bits_word hn hm copies hk),
    Generator.template slots (tapeBase_word hm) (count_word.mul hm) (.const 1),
    process_template base hn hm hk hy⟩

end Dimensions

structure Stages (r : ℕ) where
  room : 56 ≤ r
  schedule : Flat.CPU r
  ticketsArgs : Flat.CPU r
  signsArgs : Flat.CPU r
  solve : Flat.CPU r

namespace Stages
variable (S : Stages r) (d : Dimensions)

include S in
theorem enough : 32 ≤ r := le_trans (by decide) S.room

def driver : Driver r := ⟨S.room,.seq (.cpu S.schedule) <| .seq
  (.seq (Generator.code slots S.enough S.ticketsArgs) <| .seq
    (Generator.code slots S.enough S.signsArgs) (.cpu S.solve))
  (.cpu (Registers.rename (Registers.initial S.enough) storeScale))⟩

def Implements (i : ℕ) :=
  ∀ (d : Dimensions) (s : Source), Parameters.width d.size i ≤ s.width →
    let impl := Refinement s (Linked Dimensions.bank d S.enough) (Parameters.time d.size i)
    impl d.schedule S.schedule ∧ impl d.ticketsArgs S.ticketsArgs ∧
    impl d.signsArgs S.signsArgs ∧ impl d.solve S.solve

theorem compile : ∃ r i, ∃ S : Stages r, S.Implements i := by
  obtain ⟨h₁,h₂,h₃⟩ := Dimensions.templates
  obtain ⟨a,A⟩ := Dimensions.schedule_template.compile
  obtain ⟨b,B⟩ := h₁.compile
  obtain ⟨c,C⟩ := h₂.compile
  obtain ⟨d,D⟩ := h₃.compile
  let i := max (max a b) (max c d)
  let r := 56+i
  have room : 32+4+i < r := by unfold r; omega
  obtain ⟨p,P⟩ := A.mono (show a ≤ i by unfold i; omega) r room
  obtain ⟨q,Q⟩ := B.mono (show b ≤ i by unfold i; omega) r room
  obtain ⟨u,U⟩ := C.mono (show c ≤ i by unfold i; omega) r room
  obtain ⟨v,V⟩ := D.mono (show d ≤ i by unfold i; omega) r room
  exact ⟨r,i,⟨Nat.le_add_right ..,p,q,u,v⟩,fun d s w =>
    ⟨P d s w,Q d s w,U d s w,V d s w⟩⟩

theorem compiled (h : S.Implements i) : S.driver.Compiled Dimensions.build i := by
  intro d s w
  obtain ⟨a,b,c,e⟩ := h d s w
  have finish := Linked.fixed Dimensions.bank d S.enough s storeScale
    (one_le_time (n := d.size) (k := i))
  exact (a.online.seq (((Generator.sim b one_le_time).seq
    ((Generator.sim c one_le_time).seq e.online)).seq finish.online)).mono le_rfl (Nat.zero_le _)

private theorem quiet (p q a b : Block r) (c e : Flat.CPU r) (out : Fin r) :
    Quiet ((p.seq (q.seq ((a.seq (b.seq (.cpu c))).seq (.cpu e)))).program out)
      (0+p.size+q.size+a.size+b.size) := by
  simpa only [Block.program,Block.emit,Block.size,Nat.zero_add,Nat.add_assoc,List.append_assoc]
    using quiet_pair ((p.seq q).seq a) b c e out

theorem limit {init : Flat.CPU r} {setup : ℕ} {xs : Cells} (G : Graph d.n d.m)
    (h : S.Implements i) (hy : 0 < d.Y)
    (ready : ∃ y, Cslib.GenericRAM.Exec w init (initialState r xs) y setup ∧
      Linked Dimensions.bank d S.enough (initialState 32 (request G d.K d.Y)) y)
    (space : Allocation d.n d.m d.count d.K d.Y d.factorBase u w)
    (fit : d.Y < 2^w) (wide : Parameters.width d.size i ≤ w)
    (pc : (S.driver.withSetup init).size < 2^w) (two : 2^1 < 2^w) :
    QueryLimit (step (Source.coin w two) ((S.driver.withSetup init).program (S.driver.out 23)))
      (0,initialState r xs) (bitCount d.n d.m d.count d.K) := by
  have place := Placed.top (s := Source.coin w two) (S.driver.withSetup init) (S.driver.out 23) pc
  obtain ⟨a,b,c,_⟩ := h d (Source.coin w two) wide
  obtain ⟨y,go,rel⟩ := ready
  have cap := space.large
  have pos := Nat.two_pow_pos u
  have pool := pool_fit space.factor
  have bits := (Machine.Stream.width_limits space.factor).2.2.1
  unfold Dimensions.factorBase batchEnd batchBase tapeBase at cap
  obtain ⟨z,run,_⟩ := d.schedule_spec G hy fit (by omega) space.rows
  obtain ⟨v,⟨t,_,ex⟩,out⟩ := a.exec one_le_time rel run
  refine QueryLimit.chain (place.left.cpu go) (QueryLimit.chain (place.right.left.cpu ex) ?_)
  rw [bitCount]
  refine Generator.limit b one_le_time
    (by unfold poolStart Dimensions.factorBase batchEnd batchBase tapeBase; omega)
    (bits.trans (by omega)) place.right.right.left.left out.args ?_
  intro j hj
  rw [← Nat.one_mul (d.count*d.m),← Nat.add_zero (1*(d.count*d.m))]
  refine Generator.limit c one_le_time (by unfold tapeBase; omega) two
    place.right.right.left.right.left hj ?_
  intro k _
  exact (quiet _ _ _ _ _ _ _).queryLimit le_rfl

end Stages

/-- Every clock, including clocks beyond the advertised deadline.
No compiler slowdown enters this bound. -/
def BitBudget (prog : Program r) (w : ℕ) (xs : Cells) (d : Dimensions) :=
  (∀ wide : 2^1 < 2^w, QueryLimit (step (Source.coin w wide) prog)
    (0,initialState r xs) (bitCount d.n d.m d.count d.K)) ∧
  bitCount d.n d.m d.count d.K ≤ 700000*(cubic d.n d.m d.K*levels (d.m+d.n) d.K)+d.count*d.m

end GraphAlgorithms.Graph.Resistance.Request

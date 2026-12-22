import Algorithms.Graph.DynamicForest.PathInput
import Algorithms.Machine.Record.Header
import Algorithms.Graph.DynamicForest.PathBatch

/-! Start from zero registers and a list of cells. The header precedes the requests and restores the first leaf. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open RAMLib.Registers
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {e : Event V} {es : List (Event V)}
variable {z u : Bank} {i stop o : ℕ}

def first (a : Layout V) (b : ℕ) := endLinks a (limit a b) + 7

def params (a : Layout V) (b o : ℕ) : List (ℕ ⊕ ℝ) :=
  [.inl (2*a.size),.inl (a.buffer b),.inl a.start,.inl (limit a b),
    .inl (first a b),.inl o]

def forestEntry (a : Layout V) (b : ℕ) (f : V → ℝ) (up : V → Option V) (o : ℕ) (tail : List (ℕ ⊕ ℝ)) :
    Cslib.GenericRAM.State real 45 :=
  RAMLib.Algebraic.Header.entry 45 (memory a (limit a b) f up)
    (endLinks a (limit a b)) (params a b o) tail

def entry (a : Layout V) (b : ℕ) (f : V → ℝ) (up : V → Option V) (es : List (Event V)) :=
  forestEntry a b f up (first a b+3*es.length) (requests a es)

def boot : Code real 45 :=
  .seq (RAMLib.Algebraic.Header.load 0 1 44 6 [2,12,20,24,42,43])
    (.seq (.op (.copy 22 12)) (.op (.copy 44 43)))

theorem forestBoot_spec (labels : V ↪ Fin n) (small : n < 2^b) (width : 2*b+10 ≤ w)
    (f : V → ℝ) (up : V → Option V) (tail : List (ℕ ⊕ ℝ))
    (room : first (arena b labels) b ≤ o) (fit : o < 2^w) :
    let a := arena b labels
    ∃ t, Exec w boot (forestEntry a b f up o tail).data t 19 ∧
      Stored w b a (limit a b) up (Index.init f).paths (core t) ∧
      OutputsSlice t.mem (first a b) tail ∧ t.regs 42 = .inl (first a b) ∧
      t.regs 43 = .inl o ∧ t.regs 44 = .inl o := by
  let a := arena b labels
  let p := limit a b
  let i := endLinks a p
  have pos : 0 < a.start := a.positive
  have base : a.start ≤ a.buffer b := Nat.le_add_right _ _
  have buf : a.buffer b ≤ p := Nat.le_add_right _ _
  have eq : i = p+a.start+2*a.size := rfl
  change i+7 ≤ o at room
  have init := initial_store labels small width f up none
  have valid : RAMLib.Algebraic.Record.Valid w
      (memory a p f up 0 :: params a b o) := by
    have field : memory a p f up 0 = .inr (Function.extend (fun x => (a.label x).val)
      f (fun _ => 0) 0) := by simp [memory,pos,leafData]
    rw [field]
    simp only [RAMLib.Algebraic.Record.Valid,List.mem_cons,List.not_mem_nil,or_false,params]
    intro u hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [admissible,decide_eq_true_eq]
    all_goals try simp only [show first a b = i+7 from rfl,show limit a b = p from rfl]
    all_goals omega
  obtain ⟨s,run,zero,one,regs,mem,ins⟩ := RAMLib.Algebraic.Header.load_spec
    (zero := (0 : Fin 45)) (one := 1) (ptr := 44) (save := 6)
    (less := fun x y : ℝ => some (decide (x < y))) (is := [2,12,20,24,42,43])
    (by omega : 0 < i) (by simp; omega) rfl valid (by decide) tail
  simp only [params,List.map_cons,List.map_nil,List.cons.injEq] at regs
  obtain ⟨stride,log,addr,stack,readPtr,writePtr,_⟩ := regs
  have copy := RAMLib.Algebraic.exec_copy (dst := 22) log (by omega : a.buffer b < 2^w)
  have copy' := RAMLib.Algebraic.exec_copy (dst := 44) (a := 43)
    (s := s.set 22 (.inl (a.buffer b))) (n := o)
    (by exact writePtr) fit
  let t := (s.set 22 (.inl (a.buffer b))).set 44 (.inl o)
  have live : Live w b a (Index.init f).paths (core t) p := by
    refine init.live.outside (fun j hj => mem j (by change j < p at hj; omega)) ?_
    intro k hk
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 12 ∨ k = 20 ∨ k = 22 ∨ k = 24 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact zero
    · exact one
    · exact stride
    · exact log
    · exact addr
    · rfl
    exact stack
  have links : Links a p up (core t) :=
    fun x => (mem _ (link_below a p x)).trans (init.links x)
  exact ⟨t,run.seq (copy.seq copy'),⟨live,init.space,links⟩,ins,readPtr,writePtr,rfl⟩

theorem boot_spec (labels : V ↪ Fin n) (small : n < 2^b) (width : 2*b+10 ≤ w)
    (f : V → ℝ) (up : V → Option V) (es : List (Event V))
    (fit : first (arena b labels) b + 4*es.length < 2^w) :
    let a := arena b labels
    ∃ t, Exec w boot (entry a b f up es).data t 19 ∧
      Stream w b a (limit a b) ⟨up,(Index.init f).paths⟩ t
        (first a b) (first a b+3*es.length) (first a b+3*es.length) es := by
  let a := arena b labels
  change first a b + 4*es.length < 2^w at fit
  obtain ⟨t,run,stored,ins,readPtr,writePtr,out⟩ := forestBoot_spec labels small width f up
    (requests a es) (Nat.le_add_right (first a b) (3*es.length)) (by omega)
  exact ⟨t,run,stored,ins,readPtr,writePtr,out,rfl,
    Nat.le_add_right _ _,le_rfl,by change first a b+3*es.length+es.length < _; omega⟩

end GraphAlgorithms.DynamicForest.Machine

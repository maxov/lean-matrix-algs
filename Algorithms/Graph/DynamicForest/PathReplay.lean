import Algorithms.Graph.DynamicForest.PathBoot

/-! A single flat program for root queries and link and cut operations, including loading the header and halting. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open RAMLib.Registers
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {e : Event V} {es : List (Event V)}

def replay : Code real 45 := .seq boot batch

def width (b : ℕ) := 2*b+14

theorem replay_size : replay.size = 8256 := by rfl

theorem replay_fit (labels : V ↪ Fin n) (small : n < 2^b) (count : es.length ≤ 2^(2*b+10)) :
    first (arena b labels) b + 4*es.length < 2^width b := by
  have h := arena_room labels small.le (le_refl (2*b+10))
  have pos := Nat.two_pow_pos (2*b+10)
  unfold first endLinks width
  rw [show 2*b+14 = 2*b+10+4 by omega,pow_add]
  rw [show (arena b labels).size = n from rfl]
  omega

variable [Fintype V]

theorem replay_spec (legal : Legal P es) (rep : Represents P up) (f : V → ℝ)
    (labels : V ↪ Fin (Fintype.card V)) (size : Fintype.card V < 2^b)
    (count : es.length ≤ 2^(2*b+10)) :
    let a := arena b labels
    let out := execute b (Fintype.card V) ⟨up,(Index.init f).paths⟩ es
    Answers P es out.1 ∧
    ∃ j, ExecutesSlice (width b) (replay.program 43) (entry a b f up es) (replies a out.1) j ∧
      j ≤ batchCost b es.length out.2 + 20 ∧
      j ≤ batchCost b es.length (es.length * (1+3*b) + potential P (fun _ _ => False)) + 20 := by
  let a := arena b labels
  let idx : Index V := ⟨up,(Index.init f).paths⟩
  have ok : idx.Valid P (fun _ _ => False) f := ⟨rep,(Index.initial _).paths,⟨by simp,by simp⟩⟩
  have wide : 2*b+10 ≤ width b := by unfold width; omega
  have fit := replay_fit labels size count
  obtain ⟨s,load,stream⟩ := boot_spec labels size wide f up es fit
  obtain ⟨t,⟨m,le,run⟩,mem,ret,_⟩ := batch_spec legal ok size stream
  have pc : replay.size < 2^width b := by
    rw [replay_size]
    exact lt_of_lt_of_le (by decide : 8256 < 2^14)
      (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  have bound := legal.execute_bound ok size
  have step : Exec (width b) replay (entry a b f up es).data t (19+m) := load.seq run
  change first a b + 4 * es.length < _ at fit
  change t.regs 43 = .inl (first a b+3*es.length) at ret
  have halt := executesSlice_program step 43 pc ret (by omega)
    (by rw [replies_length]; omega) mem (by
      intro v hv
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact decide_eq_true (stream.stored.space.bound y))
  refine ⟨(legal.execute_spec ok size).1,19+m+1,halt,by change 19+m+1 ≤ batchCost b es.length (execute b (Fintype.card V) idx es).2 + 20; omega,?_⟩
  exact (show 19+m+1 ≤ batchCost b es.length
    (execute b (Fintype.card V) idx es).2 + 20 by omega).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _) _)

end GraphAlgorithms.DynamicForest.Machine

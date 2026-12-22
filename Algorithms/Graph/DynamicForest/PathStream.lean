import Algorithms.Graph.DynamicForest.PathEvent

/-! Three input words per event. The output array immediately follows the input array. -/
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

def encode (a : Layout V) (e : Event V) : List (ℕ ⊕ ℝ) :=
  [.inl (a.addr 0 e.focus),.inl (ref a (src e)),.inl (ref a (dst e))]

def requests (a : Layout V) (es : List (Event V)) := es.flatMap (encode a)

@[simp] theorem requests_length (a : Layout V) (es : List (Event V)) :
    (requests a es).length = 3*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [requests,encode,Nat.mul_succ] at *; omega

structure Stream (w b : ℕ) (a : Layout V) (p : ℕ) (idx : Index V)
    (z : Bank) (i stop o : ℕ) (es : List (Event V)) : Prop where
  stored : Stored w b a p idx.up idx.paths (core z)
  input : OutputsSlice z.mem i (requests a es)
  rs : z.regs 42 = .inl i
  endAt : z.regs 43 = .inl stop
  ws : z.regs 44 = .inl o
  count : i+3*es.length = stop
  sep : endLinks a p ≤ i
  order : stop ≤ o
  fit : o+es.length < 2^w

theorem Stored.one (ok : Stored w b a p up A (core z)) : z.regs 1 = .inl 1 := by
  obtain ⟨_,bank,_⟩ := ok.live.valid
  exact bank.init.setup.one

theorem Stored.external (ok : Stored w b a p up A (core z))
    (mem : ∀ j < endLinks a p, u.mem j = z.mem j)
    (regs : ∀ i : Fin 45, i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 ∨ i = 24 → u.regs i = z.regs i) :
    Stored w b a p up A (core u) := by
  have low := ok.live.low
  refine ⟨ok.live.outside (fun j hj => mem j (by unfold endLinks; omega)) ?_,ok.space,
    fun x => (mem _ (link_below a p x)).trans (ok.links x)⟩
  intro i hi
  apply regs (Machine.regs i)
  simp only [Machine.regs,initial,Function.Embedding.coeFn_mk,Fin.val_castLE,Fin.ext_iff] at *
  omega

def read : Code real 45 := RAMLib.Algebraic.Record.read 42 1 [18,40,41]

theorem Stream.read_spec (h : Stream w b a p idx z i stop o (e::es)) :
    ∃ y, Exec w read z y 6 ∧ Stream w b a p idx y (i+3) stop o es ∧ Request a e y ∧ y.mem = z.mem := by
  have fit := h.fit
  have endAt := h.count
  rw [List.length_cons,Nat.mul_succ] at endAt
  rw [List.length_cons] at fit
  have := h.order
  have buf := h.input
  change OutputsSlice z.mem i (_ :: _ :: _ :: requests a es) at buf
  simp only [outputsSlice_cons] at buf
  have packed : RAMLib.Algebraic.Record.Packed z i (encode a e) :=
    ⟨buf.1,buf.2.1,buf.2.2.1,trivial⟩
  have valid : RAMLib.Algebraic.Record.Valid w (encode a e) := by
    have a₁ : a.addr 0 e.focus < 2^w := h.stored.space.bound (some e.focus)
    simp [encode,RAMLib.Algebraic.Record.Valid,admissible,a₁,h.stored.space.bound]
  obtain ⟨y,run,r,vals,keep,mem⟩ := RAMLib.Algebraic.Record.read_spec [18,40,41] h.rs
    h.stored.one (by decide) (by decide) (by decide) (by decide) (by simp; omega) rfl packed valid
  simp only [encode,List.map_cons,List.map_nil,List.cons.injEq] at vals
  refine ⟨y,run,⟨h.stored.external (fun j _ => congrFun mem j) ?_,?_,r,
    (keep 43 (by decide) (by decide)).trans h.endAt,(keep 44 (by decide) (by decide)).trans h.ws,
    by omega,h.sep.trans (by omega),h.order,by omega⟩,⟨vals.1,vals.2.1,vals.2.2.1⟩,mem⟩
  · intro j hj; exact keep j (by omega) (by simp; omega)
  rw [mem]; exact buf.2.2.2

end GraphAlgorithms.DynamicForest.Machine

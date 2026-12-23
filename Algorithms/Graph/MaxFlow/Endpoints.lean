import Algorithms.Graph.MaxFlow.EntryKernel
import Algorithms.Graph.FairFlow.LevelOrder
import Computation.Record.FieldAt

/-! Read both endpoint labels from the already populated owner page.
The first row is a source singleton and is skipped by address arithmetic. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
open MatrixAlgorithms Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open LevelOrder Indexed.Boundary
variable {V : Type} [Fintype V] [DecidableEq V]
    {s : D} {w i j p r q a n u v x y : ℕ} {b d : Bool} {c : ℝ}

theorem label_at {ps : List (V → V)} {mem : ℕ → ℕ ⊕ ℝ} {src : V}
    (h : OutputsSlice mem p (Balance.ownerCells (tests ps) src (layers ps)))
    (l : Fin ps.length) (v : V) :
    mem (p+(Fintype.card V+1)*(l.val+1)+(Fintype.equivFin V v).val) =
      .inl (label ps l v).val := by
  let k : Fin (seedOwners (layers ps) src).length :=
    ⟨l.val+1,by rw [seedOwners_length,Fintype.card_fin]; omega⟩
  apply Record.fieldAt (row := Indexed.Boundary.labels) h (fun x _ => labels_length x)
    k (Nat.lt_succ_of_lt (Fintype.equivFin V v).isLt)
  have hk : (seedOwners (layers ps) src).get k =
      Balance.ordinaryOwner (layers ps) ((order ps.length).symm l) ∘ (Fintype.equivFin V).symm := by
    rw [List.get_eq_getElem]
    simp only [k,seedOwners,COO.Layered.ownerList,options,← order_list,List.map_cons,
      List.getElem_cons_succ,List.getElem_map,List.getElem_ofFn,Function.comp_def,Balance.cost_owner]
  rw [hk,ordinary_labels,Indexed.Levels.shift,
    List.getElem?_append_left (by rw [List.length_ofFn]; omega),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
  simp [Congestion.labels,label_val,Nat.add_assoc]

def gather : Block :=
  .seq (.op (.alu .wordAdd 11 ![11,1])) <| .seq (.op (.alu .wordMul 11 ![16,11])) <|
  .seq (.op (.alu .wordAdd 11 ![20,11])) <|
  .seq (loadAt 5 12 17 8) <| .seq (loadAt 6 12 18 8) <| .seq (loadAt 7 12 19 8) <|
  .seq (loadAt 5 12 11 5) (loadAt 6 12 11 6)

structure Pair (s : D) (x y : ℕ) (b d : Bool) (c : ℝ) : Prop where
  left : s.regs 5 = .inl x
  right : s.regs 6 = .inl y
  cap : s.regs 7 = .inr c
  endpoint : s.regs 9 = .inl d.toNat
  sign : s.regs 10 = .inl b.toNat
  two : s.regs 13 = .inl 2

structure Pointers (s : D) (a p r q n : ℕ) : Prop where
  one : s.regs 1 = .inl 1
  stride : s.regs 16 = .inl n
  left : s.regs 17 = .inl p
  right : s.regs 18 = .inl r
  weight : s.regs 19 = .inl q
  owner : s.regs 20 = .inl a

theorem Pointers.keep {t : D} (h : Pointers s a p r q n) (f : Stable s t) :
    Pointers t a p r q n :=
  ⟨(f.reg 1 (by decide)).trans h.one,(f.reg 16 (by decide)).trans h.stride,
    (f.reg 17 (by decide)).trans h.left,(f.reg 18 (by decide)).trans h.right,
    (f.reg 19 (by decide)).trans h.weight,(f.reg 20 (by decide)).trans h.owner⟩

theorem gather_spec (idx : Index s i j b d) (ptr : Pointers s a p r q n)
    (fit : a+n*(i+1)+n < 2^w) (len : i+1 < 2^w)
    (left : p+j < 2^w) (right : r+j < 2^w) (cost : q+j < 2^w)
    (hu : u < n) (hv : v < n) (hx : x < 2^w) (hy : y < 2^w)
    (src : s.mem (p+j) = .inl u) (dst : s.mem (r+j) = .inl v) (cap : s.mem (q+j) = .inr c)
    (a₁ : s.mem (a+n*(i+1)+u) = .inl x) (a₂ : s.mem (a+n*(i+1)+v) = .inl y) :
    ∃ t, Exec w gather s t 13 ∧ Pair t x y b d c ∧ Stable s t := by
  have go : Exec w gather s _ 13 :=
    thenDo 12 (exec_wordAdd idx.level ptr.one len) <|
    thenDo 11 (exec_wordMul (by exact ptr.stride) rfl (by omega : n < 2^w) len (by omega)) <|
    thenDo 10 (exec_wordAdd (by exact ptr.owner) rfl (by omega : a+n*(i+1) < 2^w)) <|
    thenDo 8 (exec_loadWordAt (by exact ptr.left) (by exact idx.row) left (by omega : u < 2^w)
      (by exact src)) <|
    thenDo 6 (exec_loadWordAt (by exact ptr.right) (by exact idx.row) right (by omega : v < 2^w)
      (by exact dst)) <|
    thenDo 4 (exec_loadFieldAt (by exact ptr.weight) (by exact idx.row) cost (x := c)
      (by exact cap)) <|
    thenDo 2 (exec_loadWordAt rfl rfl (by omega : a+n*(i+1)+u < 2^w) hx (by exact a₁))
      (exec_loadWordAt rfl rfl (by omega : a+n*(i+1)+v < 2^w) hy (by exact a₂))
  refine ⟨_,go,⟨rfl,rfl,rfl,idx.endpoint,idx.sign,idx.two⟩,?_,fun _ _ => rfl⟩
  intro z hz
  simp [work] at hz
  simp [Data.set,hz]

structure Chosen (s : D) (x y : ℕ) (b d : Bool) (c : ℝ) : Prop extends Pair s x y b d c where
  key : s.regs 8 = .inl (if d then x else y)

theorem Pair.select (h : Pair s x y b d c) (wide : 1 < 2^w) (one : s.regs 1 = .inl 1)
    (hx : x < 2^w) (hy : y < 2^w) :
    ∃ t, Exec w choose s t 3 ∧ Chosen t x y b d c ∧ Stable s t := by
  obtain ⟨t,go,key,f⟩ := choose_spec wide hx hy one h.endpoint h.left h.right
  exact ⟨_,go,⟨⟨(f.reg 5 (by decide)).trans h.left,(f.reg 6 (by decide)).trans h.right,
    (f.reg 7 (by decide)).trans h.cap,(f.reg 9 (by decide)).trans h.endpoint,
    (f.reg 10 (by decide)).trans h.sign,(f.reg 13 (by decide)).trans h.two⟩,key⟩,
    f.mono (by simp [work]) le_rfl⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries

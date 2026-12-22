import Algorithms.Graph.FairFlow.Surviving
import Algorithms.Graph.FairFlow.ActiveWeight

/-! Append the original and restricted root weights to the supply
array. Each call scans the regional adjacency lists once. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
variable [DecidableEq V] [Fintype E] [DecidableEq E] {order : Fin m ≃ E}
    {tape : Tape V b (confidence b b)} {game : Block}
local notation "top" => Incidences.limit a N m
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}
variable {W : Finset V}

def weightOffset (restricted : Bool) (n : ℕ) := if restricted then n+n else n

def weightAddress (res : Bool) : Block :=
  .seq (.op (.alu .wordAdd 15 ![22,2]))
    (if res then .op (.alu .wordAdd 15 ![15,2]) else .skip)

theorem weightAddress_spec {c : ℕ} (res : Bool) (ptr : s.regs 22 = .inl r) (len : s.regs 2 = .inl c)
    (fit : r+weightOffset res c < 2^w) :
    ∃ t, ExecWithin w (weightAddress res) s t 2 ∧ t.regs 15 = .inl (r+weightOffset res c) ∧
      t.mem = s.mem := by
  have low : c ≤ weightOffset res c := by cases res <;> simp [weightOffset]
  have step := exec_wordAdd (dst := 15) ptr len (by omega : r+c < 2^w)
  cases res
  · exact ⟨_,⟨1,by decide,step.seq .skip⟩,rfl,rfl⟩
  rw [weightOffset,ite_eq_left rfl,← Nat.add_assoc] at fit ⊢
  exact ⟨_,(step.seq (exec_wordAdd (a := 15) (b := 2) (dst := 15) (u := r+c) (v := c) rfl len fit)).within,rfl,rfl⟩

def trimWeight (res : Bool) : Block :=
  .seq (.op (.copy 17 22)) <| .seq (weightAddress res) <|
  .seq (if res then activeWeight else weightColumn) (.op (.copy 22 17))

def trimValue (G : Network V E) (P : V → V) (A W : Finset V) (res : Bool) :=
  if res then remainingWeight G P W else G.rootWeight P A

theorem trimWeight_spec (res : Bool) (h : live T s)
    (ptr : s.regs 22 = .inl l.supply) (sub : W ⊆ x.vertices)
    (flags' : OutputsSlice s.mem l.mask (flags x.vertices W))
    (space : l.supply+3*x.vertices.card ≤ endAt) :
    let p := l.supply+weightOffset res x.vertices.card
    ∃ t, ExecWithin w (trimWeight res) s t (32*G.regionSize x.vertices+26) ∧
      t.regs 22 = .inl l.supply ∧ Kernel.Outside s t p x.vertices.card ∧
      OutputsSlice t.mem p (column x.vertices (trimValue G (last id ps) x.vertices W res)) := by
  intro p
  have le := h.toCall.bounds.2.2.2.bounds
  have room := h.room
  have low : l.limit ≤ l.supply := Nat.le_add_right ..
  have range : l.supply ≤ p ∧ p+x.vertices.card ≤ endAt := by
    cases res <;> simp only [p,weightOffset,↓reduceIte,Bool.false_eq_true] <;> omega
  have save := exec_copy (dst := 17) ptr (by omega : l.supply < 2^w)
  let v := s.set 17 (.inl l.supply)
  obtain ⟨d,go,dst,same⟩ := weightAddress_spec (s := v) (r := l.supply) (c := x.vertices.card)
    res ptr h.active.len (by omega : p < 2^w)
  have pre := save.within.seq go
  have keep (j : Reg) (hj : j ≠ 15) (hj' : j ≠ 17) : d.regs j = s.regs j :=
    Frame.saved pre _ (by cases res <;> simp [weightAddress,Frame.destination,hj.symm,hj'.symm])
  let row := top+N+ps.length*N
  have addr : l.base = row+N+N := by rw [h.layoutEq]; simp only [layout,row]; omega
  have before : l.base ≤ l.pending+Indexed.GroupStream.size ys := by omega
  have stop := h.active.data.active
  have tmp : l.tmp = l.mask+N := rfl
  have hd := (h.toCall.keep (t := d) same).weights
  have fixed := (keep 16 (by decide) (by decide)).trans (h.active.data.base.trans (congrArg Sum.inl addr))
  have src := (keep 14 (by decide) (by decide)).trans h.active.data.src
  have len := (keep 2 (by decide) (by decide)).trans h.active.len
  have zero := (keep 0 (by decide) (by decide)).trans h.active.data.zero
  have one := (keep 1 (by decide) (by decide)).trans h.active.data.one
  have data : OutputsSlice d.mem (l.pending+Indexed.GroupStream.size ys) (vertices enumV x.vertices) := by rw [same]; exact h.active.data.head.1
  have label := (h.toCall.keep (t := d) same).label
  have scan : ∃ u, ExecWithin w (if res then activeWeight else weightColumn) d u
      (32*G.regionSize x.vertices+22) ∧ Kernel.Outside d u p x.vertices.card ∧
      OutputsSlice u.mem p (column x.vertices (trimValue G (last id ps) x.vertices W res)) := by
    have fit := range.2.trans_lt room
    cases res
    · obtain ⟨u,run,fr,out⟩ := hd.column (Incidences.adjacency order G) zero one fixed src len
        dst (by omega) (by omega) (by omega) fit label data
      exact ⟨u,run.mono (by omega),fr,by rw [column_eq]; exact out⟩
    exact hd.activeWeight (Incidences.adjacency order G) sub zero one
      ((keep 11 (by decide) (by decide)).trans h.weighed.zero)
      ((keep 18 (by decide) (by decide)).trans h.active.data.tmp) fixed src len dst
      (by omega) (by omega) stop (by omega) fit label data (by rw [same]; exact flags')
  obtain ⟨u,run,fr,out⟩ := scan
  have back := exec_copy (dst := 22) (n := l.supply)
    ((Frame.saved run 17 (by cases res <;> decide)).trans
      (Frame.saved go 17 (by cases res <;> decide))) (by omega : l.supply < 2^w)
  exact ⟨_,(save.within.seq (go.seq (run.seq back.within))).mono (by omega),
    rfl,fun j hj => (fr j hj).trans (congrFun same j),out⟩

end GraphAlgorithms.Congestion.Network.Traversal

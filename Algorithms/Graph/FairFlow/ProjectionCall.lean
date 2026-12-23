import Algorithms.Graph.FairFlow.ApplyLayers
import Algorithms.Graph.FairFlow.SaveRound

/-! Save the traversal registers and run a stored chain above the
scratch column. A word after the saved registers points just past
the matrices, where one temporary output vector fits. -/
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

def Layout.header (l : Layout n) := l.limit+savedRound.length
def Layout.layers (l : Layout n) := l.header+1

def openChain : Block :=
  .seq (.op (.copy 14 2)) <| .seq (.op (.copy 12 18)) <|
  .seq (.op (.load 16 22)) (.op (.alu .wordAdd 15 ![22,1]))

def project : Block :=
  .seq (.op (.alu .wordAdd 22 ![18,3])) <|
  Algebraic.Record.withSaved 22 1 savedRound (.seq openChain COO.Chain.run)

theorem openChain_spec (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl n)
    (vec : s.regs 18 = .inl q) (ptr : s.regs 22 = .inl p) (endPtr : s.mem p = .inl r)
    (lo : q+n ≤ p) (hi : p+1 ≤ r) (room : r+n < 2^w) :
    ∃ t, Exec w openChain s t 4 ∧ COO.Chain.Header n (p+1) q r t ∧ t.mem = s.mem := by
  unfold openChain
  exact ⟨_,thenDo 3 (exec_copy len (by omega)) <|
    thenDo 2 (exec_copy (n := q) (by exact vec) (by omega)) <|
    thenDo 1 (exec_read (a := p) (v := .inl r) (by exact ptr) (by exact endPtr)
      (by omega) (decide_eq_true (by omega : r < 2^w)))
      (exec_wordAdd (u := p) (v := 1) (by exact ptr) (by exact one) (by omega)),
    ⟨one,rfl,rfl,rfl,rfl⟩,rfl⟩

structure StoredLayers (G : Network V E) (l : Layout (Fintype.card V)) (A : Finset V)
    (y : Position V) (i endAt : ℕ) (mem : ℕ → ℕ ⊕ ℝ) : Prop where
  stored : ∃ (ls : G.Stack A) (r : ℕ), G.LayerHistory A y ls ∧ ls.length ≤ i ∧
    mem l.header = .inl r ∧ l.layers+(COO.Chain.cells (operator A) ls).length = r ∧
    OutputsSlice mem l.layers (COO.Chain.cells (operator A) ls) ∧ r+A.card ≤ endAt

omit [DecidableEq E] in
/-- Recover the history at the caller's cursor. The header determines the
end unambiguously, even when stopped rounds appended no layer. -/
theorem StoredLayers.atCursor {mem : ℕ → ℕ ⊕ ℝ}
    (h : StoredLayers G l A y i endAt mem) (ptr : mem l.header = .inl r) :
    ∃ ls : G.Stack A, G.LayerHistory A y ls ∧ ls.length ≤ i ∧
      l.layers+(COO.Chain.cells (operator A) ls).length = r ∧
      OutputsSlice mem l.layers (COO.Chain.cells (operator A) ls) ∧ r+A.card ≤ endAt := by
  obtain ⟨ls,j,hist,len,addr,eq,data,space⟩ := h.stored
  cases Sum.inl.inj (addr.symm.trans ptr)
  exact ⟨ls,hist,len,eq,data,space⟩

theorem StoredLayers.replay (hist : StoredLayers G l x.vertices y i endAt s.mem)
    (h : live i s) (ε : V → Bool)
    (signs : OutputsSlice s.mem l.tmp (column x.vertices (projection initial ε))) :
    ∃ t, ExecWithin w project s t (i*(75*G.regionSize x.vertices+23)+47) ∧ live i t ∧
      OutputsSlice t.mem l.tmp (column x.vertices (projection y.rows ε)) ∧
      StoredLayers G l x.vertices y i endAt t.mem ∧
      (∀ j, j < l.tmp → t.mem j = s.mem j) ∧ Preserved l endAt s t := by
  obtain ⟨ls,r,hist,len,addr,eq,data,room⟩ := hist.stored
  have lo : l.tmp+x.vertices.card ≤ l.limit := Nat.add_le_add_left (card_le_univ _) _
  have upper := h.room
  have hd : l.header = l.limit+savedRound.length := rfl
  have body : l.layers = l.header+1 := rfl
  have add := exec_wordAdd (dst := 22) h.active.data.tmp h.size (by omega : l.limit < 2^w)
  let u := s.set 22 (.inl l.limit)
  have kept : savedRound.map u.regs = savedRound.map s.regs := rfl
  let Q (v : D) := OutputsSlice v.mem l.tmp (column x.vertices (projection y.rows ε)) ∧
    ∀ j, (j < l.tmp ∨ l.tmp+x.vertices.card ≤ j) → (j < r ∨ r+x.vertices.card ≤ j) →
      (j < l.limit ∨ l.header ≤ j) → v.mem j = s.mem j
  obtain ⟨t,call,_,regs,v,⟨out,rest⟩,fr⟩ := Algebraic.Record.withSavedAt_spec
    (s := u) (w := w) (body := .seq openChain COO.Chain.run) (ptr := 22) (one := 1)
    (b := 4+(ls.length*(75*G.regionSize x.vertices+23)+2)) (p := l.limit)
    savedRound rfl h.active.data.one (by decide) (by decide) (by decide) (by decide)
    (by omega) (by rw [kept]; exact h.valid) Q (by
      intro d ptr push
      have same (j) (g : j < l.limit ∨ l.header ≤ j) : d.mem j = s.mem j :=
        push.mem j (by simp; omega)
      change d.regs 22 = .inl l.header at ptr
      obtain ⟨e,setup,header,mem⟩ := openChain_spec ((push.reg 1 (by decide)).trans h.active.data.one)
        ((push.reg 2 (by decide)).trans h.active.len) ((push.reg 18 (by decide)).trans h.active.data.tmp)
        ptr ((same _ (by omega)).trans addr) (by omega) (by omega) (room.trans_lt upper)
      have saved (j) (g : j < l.limit ∨ l.header ≤ j) : e.mem j = s.mem j :=
        (congrFun mem _).trans (same _ g)
      obtain ⟨z,go,res,safe⟩ := applyLayers hist ε header
        (Algebraic.Record.keepSlice data (fun j hj _ => saved j (by omega)))
        (Algebraic.Record.keepSlice signs (by
          intro j _ hj
          rw [column_length] at hj
          exact saved j (by omega))) (by omega) eq (room.trans_lt upper)
      have exec := setup.within.seq go
      exact ⟨z,exec,Frame.saved exec 22 (by rfl),Frame.saved exec 1 (by rfl),
        fun j a b => (safe _ (by omega) (by omega)).trans (congrFun mem _),res,
        fun j a b c => (safe j a b).trans (saved j c)⟩)
  have limit := h.toCall.bounds.2.2.1
  have base := h.toCall.bounds.2.2.2.bounds
  have count : savedRound.length = 10 := rfl
  have go : ExecWithin w project s t (i*(75*G.regionSize x.vertices+23)+47) :=
    (add.within.seq call).mono (by have := Nat.mul_le_mul_right (75*G.regionSize x.vertices+23) len; omega)
  have low (j) (hj : j < l.tmp) : t.mem j = s.mem j :=
    (congrFun fr.mem_eq _).trans (rest j (by omega) (by omega) (by omega))
  have high (j) (hj : l.header ≤ j) (gj : j < r ∨ endAt ≤ j) : t.mem j = s.mem j :=
    (congrFun fr.mem_eq _).trans (rest j (by omega) (by omega) (by omega))
  refine ⟨t,go,h.recover go (regs.trans kept) (by decide) (fun j hj => low j (by omega)),
    by rw [fr.mem_eq]; exact out,
    ⟨ls,r,hist,len,(high _ le_rfl (by omega)).trans addr,eq,
      Algebraic.Record.keepSlice data (fun j hj gj => high j (by omega) (by omega)),room⟩,low,?_⟩
  intro j g
  rcases g with g|g
  · exact low j (by omega)
  exact high j (by omega) (.inr g)

end GraphAlgorithms.Congestion.Network.Traversal

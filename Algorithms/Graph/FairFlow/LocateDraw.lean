import Algorithms.Graph.FairFlow.DrawAddress

/-! Read the draw pointer at a positive call. The one-based level
count also gives the number of stored rows for local cut tests. -/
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

def locateDraw : Block :=
  .seq locateLevel (.seq (Algebraic.Record.read 7 1 [9,10,12]) drawAddress)

structure Positioned (n p a b i j q : ℕ) (s : D) (r : ℕ := 0) : Prop where
  size : s.regs 3 = .inl n
  table : s.regs 4 = .inl p
  levels : s.regs 5 = .inl (i+1)
  dir : s.regs 7 = .inl a
  draw : s.regs 20 = .inl (drawBase q b n i j+r*n)
  rounds : s.regs 21 = .inl (gameRounds b (confidence b b)-r)

theorem Call.vertices (h : Call G order q a w endAt ps l x s) :
    0 < x.vertices.card ∧ 0 < N := by
  have pos := h.positive
  have ne : x.vertices ≠ ∅ := by
    intro he
    simp [weight,he] at pos
  have hp := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
  exact ⟨hp,hp.trans_le (card_le_univ _)⟩

theorem Call.locate (h : Call G order q a w endAt ps l x s)
    (fixed : Fixed l s) (price : Weighed G ps x s) :
    ∃ t, Exec w locateDraw s t 20 ∧
      Positioned N top a b ps.length (depth b-x.remaining) q t ∧ t.mem = s.mem := by
  have lim := h.limit.trans_lt h.room
  have fit := (fits_level N h.level).trans_lt lim
  have hi : top+N+N+ps.length*N+N < 2^w :=
    by rw [Layout.space] at fit; simp only [layout] at fit; omega
  have le := h.weights.addr
  have sz := h.space
  have pos := h.vertices.2
  obtain ⟨u,start,size,table,level,ptr,mem⟩ := locateLevel_spec fixed.zero fixed.one h.weights.ncell
    h.weights.dir h.weights.dest (by rw [fixed.base,h.layoutEq]; rfl) pos (by omega) le hi
  have dep : depth b < 2^w := by unfold bound at lim; omega
  have wide : gameRounds b K*N < 2^w := by
    have mul := Nat.le_mul_of_pos_left (gameRounds b K*N)
      (h.remaining.trans_le h.depthBound)
    have big := Nat.le_mul_of_pos_left (depth b*(gameRounds b K*N))
      (Nat.zero_lt_of_lt h.level)
    unfold signCount at sz
    omega
  have pack : Algebraic.Record.Packed u (a-3) (metadata q b N) := by
    have info := h.info
    rw [metadata,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at info
    exact ⟨(congrFun mem _).trans info.1,(congrFun mem _).trans info.2.1,
      (congrFun mem _).trans info.2.2.1,trivial⟩
  obtain ⟨v,read,addr,data,k,rest⟩ := Algebraic.Record.read_spec (w := w) [9,10,12] ptr
    ((Frame.saved start.within 1 (by decide)).trans fixed.one) (by decide) (by decide)
    (by decide) (by decide) (by simp; omega) rfl pack (by
      simp [metadata,Algebraic.Record.Valid,admissible,dep,wide,show q < 2^w by omega])
  simp only [List.map_cons,List.map_nil,List.cons.injEq,metadata] at data
  obtain ⟨qreg,dreg,wreg,_⟩ := data
  obtain ⟨t,go,out,num,last⟩ := drawAddress_spec pos h.level h.remaining h.depthBound
    ((k _ (by decide) (by decide)).trans size) ((k _ (by decide) (by decide)).trans level)
    qreg dreg wreg ((k _ (by decide) (by decide)).trans
      ((Frame.saved start.within 15 (by decide)).trans price.depth)) (by omega : q+signCount b N < 2^w)
  simp only [List.length_cons,List.length_nil] at addr
  rw [Nat.sub_add_cancel (by omega : 3 ≤ a)] at addr
  exact ⟨_,start.seq (read.seq go),
    ⟨(Frame.saved go.within 3 (by decide)).trans ((k _ (by decide) (by decide)).trans size),
      (Frame.saved go.within 4 (by decide)).trans ((k _ (by decide) (by decide)).trans table),
      (Frame.saved go.within 5 (by decide)).trans ((k _ (by decide) (by decide)).trans level),
      (Frame.saved go.within 7 (by decide)).trans addr,by simpa using out,num⟩,last.trans (rest.trans mem)⟩

end GraphAlgorithms.Congestion.Network.Traversal

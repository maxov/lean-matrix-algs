import Applications.Cut.Uniform.Routing.OwnerRows
import Applications.Cut.Uniform.SparseTests.Owners.Install

/-! Pack the pricing coordinates from stored partitions and a graph
with the same physical vertex numbering. Only the scratch histogram
and the packing area can change. -/
noncomputable section
namespace UniformCut.Routing.Partitions
open GraphAlgorithms.Congestion MatrixAlgorithms MatrixAlgorithms.Kernel
open MatrixAlgorithms.Indexed.RowHistogram RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic SparseTests
variable {V : Type} [Fintype V] [DecidableEq V] (ps : List (V → V))
variable {m p q b w : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "ord" => Fintype.equivFin V
local notation "L" => ps.length*N
local notation "T" => Owners.table m

def loadRows (n m k p q : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word (k*n)))) <|
  .seq (.op (.const 4 (.word q))) <| .seq (.op (.const 5 (.word p))) <|
  .seq (.op (.const 6 (.word (Owners.table m)))) <| .seq (.op (.const 13 (.word q))) <|
  .seq (.op (.const 14 (.word (k*n)))) (.op (.const 15 (.word n)))

def packRows (n m k p q b : ℕ) : Block :=
  .seq (loadRows n m k p q) <| .seq groupRanks <|
  .seq (Owners.install m k b) Owners.program

def packTime (n m k : ℕ) := 42*(k*n)+7*Owners.fields m+48*(m*(k+1))+78

structure Space (n m k p q b w : ℕ) : Prop where
  afterRows : p+k*n ≤ q
  afterHeader : Owners.table m ≤ p
  packing : Owners.limit n m k ≤ q
  graph : q+k*n ≤ b
  room : b+COO.width m ≤ 2^w
  dim : n < 2^w
  levels : k+1 < 2^w

variable (G : GraphAlgorithms.Graph (Fintype.card V) m)

theorem packRows_size (n m b p q a : ℕ) :
    (packRows n m b p q a).size = (packRows 0 0 0 0 0 0).size := by rfl

theorem packRows_spec (rows : OutputsSlice s.mem p (ps.flatMap (Refinement.row ord)))
    (orig : OutputsSlice s.mem b (GraphAlgorithms.Edges.graphEnc.encode ⟨N,m,G⟩))
    (space : Space N m ps.length p q b w) :
    let a := Owners.input G (physical ps)
    ∃ t, ExecWithin w (packRows N m ps.length p q b) s t (packTime N m ps.length) ∧
      Owners.Packed w a t ∧
      ∀ j, q+(L) ≤ j → t.mem j = s.mem j := by
  intro a
  obtain ⟨safe,hdr,pack,graph,room,wide,levels⟩ := space
  have room' : q+(L) < 2^w := by unfold COO.width at room; omega
  have first : 1 ≤ T := by unfold Owners.table; omega
  have bound : countTests ps ≤ L := (Fintype.card_subtype_le _).trans_eq
    ((Fintype.card_congr (keyOrder ps)).trans (Fintype.card_fin _))
  have geom : Owners.Space N m ps.length (countTests ps) w := by
    refine ⟨by omega,wide,levels,?_⟩
    unfold Owners.limit Owners.columns Owners.start Owners.table Owners.fields at pack
    omega
  have boot : ∃ d, Exec w (loadRows N m ps.length p q) s d 8 ∧
      Bounds d (L) ∧ d.regs 4 = .inl q ∧ d.regs 5 = .inl p ∧ d.regs 6 = .inl T ∧
      d.regs 13 = .inl q ∧ d.regs 14 = .inl (L) ∧ d.regs 15 = .inl N ∧ d.mem = s.mem := by
    refine ⟨_,thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 6 (exec_word (by omega : L < 2^w)) <|
      thenDo 5 (exec_word (by omega : q < 2^w)) <|
      thenDo 4 (exec_word (by omega : p < 2^w)) <|
      thenDo 3 (exec_word (by omega : T < 2^w)) <|
      thenDo 2 (exec_word (by omega : q < 2^w)) <|
      thenDo 1 (exec_word (by omega : L < 2^w)) (exec_word wide),
      ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨d,init,h,ptr,src,out,cur,len,dim,mem⟩ := boot
  obtain ⟨u,go,num,tab,keep⟩ := number_rows ps (s := d) (by rw [mem]; exact rows) h
    src ptr cur len dim out wide safe room' (by omega) (by omega) (.inr hdr)
  have old (i) (hi : q+(L) ≤ i) : u.mem i = s.mem i :=
    (keep i (by omega) (by omega)).trans (congrFun mem i)
  obtain ⟨v,put,zero,pre,rest⟩ := Owners.install_spec G (physical ps)
    (Record.keepSlice orig (fun i hi _ => old i (graph.trans hi))) tab
    ((Frame.saved go 1 (by decide)).trans h.one) num
    ((Frame.saved go 15 (by decide)).trans dim) ((Frame.saved go 2 (by decide)).trans h.len)
    geom (by omega) room
  obtain ⟨t,last,ans,fr⟩ := Owners.program_spec a zero pre geom
  refine ⟨t,(init.within.seq (go.seq (put.seq last))).mono ?_,ans,fun j hj =>
    (fr j (pack.trans (by omega))).trans ((rest j (by omega)).trans (old j hj))⟩
  have cap : (Owners.pairs a).length ≤ m*(1+2*ps.length) := Owners.pairs_bound a
  change 8+(42*(L)+18+(7*Owners.fields m+15+Owners.cost m ps.length (Owners.pairs a).length)) ≤ _
  unfold packTime Owners.cost
  rw [mul_add,mul_one,← mul_assoc,mul_comm m 2,mul_assoc] at cap
  rw [mul_add m ps.length 1,mul_one]
  omega

end UniformCut.Routing.Partitions

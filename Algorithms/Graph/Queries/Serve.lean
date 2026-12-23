import Algorithms.Graph.Queries.Input

/-! Convert once, then serve the scheduled requests. The input vectors
follow the edge stream. Output vectors occupy a contiguous suffix. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) {w p q r a x n k : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V

def resultBase (n m k r : ℕ) (ds : List Direction) :=
  r+m*3+inputSize n k ds

def serve (n m k q r : ℕ) (ds : List Direction) : Block :=
  .seq (prepare n m r k 0 q) <|
  .seq (batch n k 0 q ds (r+m*3) (resultBase n m k r ds))
    (.op (.const 8 (.word (resultBase n m k r ds))))

def serviceTime (n m k : ℕ) (ds : List Direction) :=
  k*(19*n+22*m+27)+queryTime n k ds+1

/-- The operator is still available at exit, including for an empty batch. -/
structure Served (ps : List (V → V)) (qs : List (Request V)) (q x a : ℕ) (s : D) : Prop where
  operator : Stored G ps 0 q x s
  requests : OutputsSlice s.mem x (inputs ps.length qs)
  results : OutputsSlice s.mem a (answers G ps qs)

theorem serve_spec (ps : List (V → V)) (qs : List (Request V)) (wide : 1 < 2^w)
    (rows : OutputsSlice s.mem q (owners ps)) (edges : OutputsSlice s.mem r (edgeStream G))
    (data : OutputsSlice s.mem (r+M*3) (inputs ps.length qs))
    (sep : ps.length*N < q) (low : q+ps.length*N ≤ r)
    (base : a = resultBase N M ps.length r (schedule qs))
    (room : a+outputSize N ps.length (schedule qs)+N+N < 2^w) :
    ∃ t, ExecWithin w (serve N M ps.length q r (schedule qs)) s t
        (serviceTime N M ps.length (schedule qs)) ∧
      t.regs 8 = .inl a ∧ Served G ps qs q (r+M*3) a t := by
  have start : r+M*3+inputSize N ps.length (schedule qs) = a := base.symm
  obtain ⟨u,install,fs,fr⟩ := prepare_spec G (p := 0) ps wide (by omega) low (by omega) rows edges
  have ready : Stored G ps 0 q (r+M*3) u :=
    ⟨by omega,by omega,fs,Record.keepSlice rows (fun j lo _ => fr j (by omega))⟩
  have saved := Record.keepSlice (other := u.mem) data (fun j lo _ => fr j (by omega))
  obtain ⟨v,go,out,keep⟩ := ready.batch qs wide saved start.le room
  have ret : Exec w (.op (.const 8 (.word a)) : Block) v (v.set 8 (.inl a)) 1 :=
    exec_word (by omega)
  rw [serve,← base]
  refine ⟨_,(install.seq (go.seq ret.within)).mono ?_,rfl,
    ready.keep le_rfl (fun j hj => keep j (by omega)),
    Record.keepSlice saved (fun j _ hi => keep j (by rw [inputs_length] at hi; omega)),out⟩
  unfold serviceTime
  omega

open RAMLib.Online.Flat RAMLib.Registers
variable [DecidableEq E]
local notation "B" => G.autoBits
local notation "K" => G.autoBits+1
local notation "Q" => G.hierarchyBase

/-- One success event identifies the actual rows, their all-demand
approximation guarantee and every answer in the machine that halted. -/
def Delivers (qs : List (Request V)) (r a : ℕ) (P : List (V → V) → Cells → Prop)
    (y : Exit 25) :=
  y.1 = .inl a ∧ ∃ ps : List (V → V), ps.length = K ∧
    G.Approximates ps (qualityBound B (confidence B B)) ∧
    Served G ps qs Q (r+M*3) a (view (localReg 1) y.2) ∧ P ps (answers G ps qs)

def Result (qs : List (Request V)) (r a : ℕ) := Delivers G qs r a (fun _ _ => True)

omit [DecidableEq E] in
theorem resume (qs : List (Request V)) {d : Data real 25}
    (wide : 1 < 2^w) (out : G.ApproxOutput (d.regs 6,d))
    (edges : OutputsSlice d.mem r (edgeStream G)) (data : OutputsSlice d.mem (r+M*3) (inputs (K) qs))
    (low : Q+(K)*N ≤ r)
    (base : a = resultBase N M (K) r (schedule qs))
    (room : a+outputSize N (K) (schedule qs)+N+N < 2^w) :
    ∃ t, ExecWithin w (rename (localReg 1) (serve N M (K) Q r (schedule qs))) d t
        (serviceTime N M (K) (schedule qs)) ∧
      real.validMove w (t.regs 8) = true ∧ Result G qs r a (t.regs 8,t) := by
  obtain ⟨_,ps,rows,len,approx⟩ := out.rows
  have sep := before_rows G
  rw [← len] at sep low base room data ⊢
  obtain ⟨v,run,key,served⟩ := serve_spec G (s := view (localReg 1) d) ps qs wide rows edges data
    sep low base room
  obtain ⟨u,go,eq,_⟩ := invokeWithin (x := d) (Nat.le_add_right 24 1) run
  change view (localReg 1) u = v at eq
  subst v
  change u.regs 8 = .inl a at key
  exact ⟨u,go,by rw [key]; exact decide_eq_true (by omega : a < 2^w),
    key,ps,len,approx,served,trivial⟩

end GraphAlgorithms.Congestion.Network.Queries

import Algorithms.Matrix.Sparse.Diffusion.Source

/-! Scatter each entry to both endpoints, counting a loop twice.
The first scatter also initializes the output buffer. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}
local notation "Inv" => Source w q a A d
local notation "emit" => Record.Writer w (4 : Reg) (q+n) a Inv

def endpointSum (A : COO n n z) := scattered A.col A.value (scattered A.row A.value 0)

def openSums : Block :=
  .seq (.op (.copy 13 4)) <| .seq (.op (.copy 2 12)) <|
    .seq (.op (.copy 7 15)) (.op (.copy 6 17))

def sumEndpoints : Block :=
  .seq openSums <| .seq scatterFresh (.seq (.op (.copy 7 16)) scatterAdd)

theorem sumEndpoints_spec (h : Inv s) (ptr : s.regs 4 = .inl p) (lo : q+n ≤ p) (hi : p+n ≤ a) :
    ∃ t, ExecWithin w sumEndpoints s t (4*n+22*z+15) ∧ Inv t ∧
      t.regs 4 = .inl p ∧ Holds t p (endpointSum A) ∧ Outside s t p n := by
  obtain ⟨_,hr,hc,hv⟩ := h.bounds
  let v := (((s.set 13 (.inl p)).set 2 (.inl z)).set 7 (.inl (a+1))).set 6 (.inl (a+weights z))
  have setup : Exec w openSums s v 4 := by
    unfold openSums
    exact thenDo 3 (exec_copy ptr (by omega)) <|
      thenDo 2 (exec_copy (n := z) (by exact h.count) (by omega)) <|
      thenDo 1 (exec_copy (n := a+1) (by exact h.row) (by omega))
        (exec_copy (n := a+weights z) (by exact h.val) (by omega))
  obtain ⟨u,first,rows,fr⟩ := scatterFresh_spec (s := v) (w := w) (q := a+weights z) (r := a+1)
    (m := z) (n := n) ⟨h.one,rfl⟩ ptr rfl h.dim rfl rfl (by omega) hv hr (by omega) (by omega)
    h.mat.weight h.mat.row
  have addr := (fr.reg 4 (by decide)).trans ptr
  have load := exec_copy (dst := 7) ((fr.reg 16 (by decide)).trans h.col) (by omega : a+columns z < 2^w)
  let e := u.set 7 (.inl (a+columns z))
  have mat : Arrays e (a+1) (a+columns z) (a+weights z) A :=
    ⟨fun j => (fr.mem _ (by simp; omega)).trans (h.mat.row j),
      fun j => (fr.mem _ (by simp; omega)).trans (h.mat.col j),
      fun j => (fr.mem _ (by simp; omega)).trans (h.mat.weight j)⟩
  obtain ⟨t,last,_,both,keep,rest⟩ := scatterAdd_spec (s := e) (r := a+columns z) (q := a+weights z)
    ⟨(fr.reg 1 (by decide)).trans h.one,fr.reg 2 (by decide)⟩ addr (fr.reg 6 (by decide))
    rfl (by omega : z < 2^w) (by omega) hv.le hc.le (by omega) (by omega) rows mat.weight mat.col
  have run : ExecWithin w sumEndpoints s t (4*n+22*z+15) :=
    (setup.seq (first.seq (load.seq last))).within.mono (by omega)
  have same : Outside s t p n := fun j hj =>
    (rest j hj).trans (fr.mem j (by simp; omega))
  exact ⟨t,run,h.after run (by rfl) lo hi same,(keep 4 (by decide)).trans addr,both,same⟩

end MatrixAlgorithms.COO.Diffusion

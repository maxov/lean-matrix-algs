import Algorithms.Laplacian.Solve.Smoothing.Init

/-! One sparse matrix call and one fused in-place gradient update per
iteration. The step size and all the addresses survive both loops. -/
namespace GraphAlgorithms.Smoothing
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
open GraphAlgorithms.Iteration
noncomputable section

variable (z : Input) {w i : ℕ} {s start : D}

def gradient : Block :=
  .seq (loadAt 8 10 19 3) <| .seq (loadAt 9 10 20 3) <| .seq (.op (.alu .add 9 ![8,9])) <|
  .seq (loadAt 11 10 18 3) <| .seq (.op (.alu .sub 9 ![9,11])) <|
  .seq (.op (.alu .mul 9 ![15,9])) (.op (.alu .sub 8 ![8,9]))

def advance : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 19)) (update gradient)

theorem advance_spec {y : Vec z.n} (h : Fixed z w s) (rate : s.regs 15 = .inr (bound z.G)⁻¹)
    (cur : Holds s (dest z) y) (lap : Holds s (image z) (z.G.lap *ᵥ y)) :
    ∃ t, ExecWithin w advance s t (15*z.n+5) ∧
      Holds t (dest z) (step z.G z.x (bound z.G) y) ∧
      Preserves s t ∧ Outside s t (dest z) z.n := by
  have room := h.room
  have off := offsets z
  have a := exec_copy (dst := 2) h.rows (by omega : z.n < 2^w)
  have b := exec_copy (s := s.set 2 (.inl z.n)) (dst := 4) (a := 19) (n := dest z)
    (by exact h.vec) (by omega : dest z < 2^w)
  let d := (s.set 2 (.inl z.n)).set 4 (.inl (dest z))
  have run := update_spec (s := d) (element := gradient) (b := 10)
    (v := step z.G z.x (bound z.G) y) ⟨h.one,rfl⟩ (p := dest z) rfl
    (by omega : z.n < 2^w) (by omega) rfl
  suffices ∃ t, Exec w (update gradient) d t (1+(z.n*15+2)) ∧
      Writes w (update gradient) d (dest z) z.n ∧ Holds t (dest z) (step z.G z.x (bound z.G) y) ∧
      Keep d t ∧ Outside d t (dest z) z.n by
    obtain ⟨t,g,_,out,_,rest⟩ := this
    have all : ExecWithin w advance s t (15*z.n+5) := (a.seq (b.seq g)).within.mono (by omega)
    exact ⟨_,all,out,preserves all (by decide),fun i hi => rest i hi⟩
  apply run
  intro j e hpre
  let u := y j + (z.G.lap *ᵥ y) j
  have v := (hpre.keep 19 (by decide)).trans h.vec
  have p := (hpre.keep 20 (by decide)).trans h.img
  have x := (hpre.keep 18 (by decide)).trans h.rhs
  have r := (hpre.keep 15 (by decide)).trans rate
  have cy := (hpre.rest (dest z+j.val) (by omega)).trans (cur j)
  have cl := (hpre.rest (image z+j.val) (by omega)).trans (lap j)
  have cx := (hpre.rest (COO.width z.m+j.val) (by omega)).trans (h.input j)
  unfold gradient
  refine ⟨_,thenDo 8 (exec_loadFieldAt v hpre.idx (by omega) cy) <|
    thenDo 6 (exec_loadFieldAt (a := image z) (i := j.val) (x := (z.G.lap *ᵥ y) j)
      (by exact p) (by exact hpre.idx) (by omega) cl) <|
    thenDo 5 (exec_add (x := y j) (y := (z.G.lap *ᵥ y) j) rfl rfl) <|
    thenDo 3 (exec_loadFieldAt (a := COO.width z.m) (i := j.val) (x := z.x j)
      (by exact x) (by exact hpre.idx) (by omega) cx) <|
    thenDo 2 (exec_sub (x := u) (y := z.x j) rfl rfl) <|
    thenDo 1 (exec_mul (x := (bound z.G)⁻¹) (y := u-z.x j) (by exact r) rfl)
      (exec_sub (x := y j) (y := (bound z.G)⁻¹*(u-z.x j)) rfl rfl),rfl,hpre.idx,?_,rfl⟩
  intro l hl
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hl
  simp [Data.set,h8,h9,h10,h11]

def body : Block :=
  .seq (invoke Edges.laplacian.code 14 0 19 20) <|
    .seq advance (.op (.alu .wordAdd 17 ![17,1]))

theorem body_spec (h : Inv z start w i s) (hi : i < z.k) :
    ∃ t, ExecWithin w body s t (19*z.n+38*z.m+28) ∧ Inv z start w (i+1) t := by
  have off := offsets z
  have space : Space w z.n z.n 0 (dest z) (image z) z.G.cells := ⟨by omega,by omega,h.room⟩
  obtain ⟨d,run,_,out,k,rest⟩ := Implements.invoke_spec (Edges.lap_spec z.G) h.toHeader h.rows h.zero
    h.vec h.img (by decide) (by decide) (by decide) space h.data h.current
  have hd : Fixed z w d := h.toFixed.keep (fun j hj _ _ => k j hj) (fun j hj => rest j (by omega))
  obtain ⟨e,upd,ans,keep,frame⟩ := advance_spec z hd ((k 15 (by decide)).trans h.rate)
    (y := iterate z.G z.x (bound z.G) i) (fun j => (rest _ (by omega)).trans (h.current j)) out
  have saved := k.trans keep
  have inc := exec_wordAdd (dst := 17) ((saved 17 (by decide)).trans h.idx)
    ((saved 1 (by decide)).trans h.one) ((Nat.succ_le_of_lt hi).trans_lt h.fits)
  refine ⟨_,(run.seq (upd.seq inc.within)).mono (by omega),
    h.toFixed.keep (fun j hj _ ne => (Function.update_of_ne ne _ _).trans (saved j hj))
      (fun j hj => (frame _ (by omega)).trans (rest _ (by omega))),
    (saved 15 (by decide)).trans h.rate,rfl,fun j => ans j,?_⟩
  intro j hj
  exact (frame _ (by omega)).trans ((rest _ (by omega)).trans (h.rest _ hj))

end
end GraphAlgorithms.Smoothing

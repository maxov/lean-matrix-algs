import Algorithms.Machine.Memory.Scratch
import Algorithms.Graph.Electrical.Probe.Solve

namespace GraphAlgorithms.Electrical.Probe
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m q w p : ℕ} {s t : D} {G : Graph n m} {A Y : Mat q n} {c : Vec m}

def readings (G : Graph n m) (Y : Mat q n) (c : Vec m) : Mat m q :=
  Matrix.of fun e j => |G.flux (Y j) e / (c e + c e)|

def fetch : Block :=
  .seq (.op (.alu .wordMod 11 ![3,14])) <| .seq (.op (.alu .wordMul 11 ![17,11])) <|
  .seq (.op (.alu .wordAdd 11 ![15,11])) <| .seq (.op (.alu .wordDiv 9 ![3,14])) <|
  .seq (loadAt 8 10 7 9) <| .seq (loadAt 8 10 11 8) <| .seq (loadAt 10 10 5 9) <|
  .seq (loadAt 11 10 11 10) <| .seq (.op (.alu .sub 8 ![8,11])) <|
  .seq (loadAt 11 10 6 9) <| .seq (.op (.alu .mul 8 ![11,8])) <|
  .seq (loadAt 11 10 21 9) (.op (.alu .add 11 ![11,11]))

def readSample : Block :=
  .seq fetch <| .seq (checkedDiv 8 11 10) <| .seq (.op (.alu .neg 9 ![8])) (takeMax 8 9)

structure Args (n m q : ℕ) (s : D) : Prop where
  rows : s.regs 7 = .inl 1
  cols : s.regs 5 = .inl (COO.columns m)
  weights : s.regs 6 = .inl (COO.weights m)
  cap : s.regs 21 = .inl (caps n m q)
  dim : s.regs 17 = .inl n
  base : s.regs 15 = .inl (solved n m q)
  count : s.regs 14 = .inl q

theorem fetch_spec (space : Space n m q w) (h : Args n m q s)
    (edges : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords)
    (cap : Holds s (caps n m q) c) (values : Holds s (solved n m q) (flat Y))
    (i : Fin (m*q)) (idx : s.regs 3 = .inl i.val) :
    ∃ t, Exec w fetch s t 19 ∧ t.regs 8 = .inr (G.flux (Y i.modNat) i.divNat) ∧
      t.regs 11 = .inr (c i.divNat + c i.divNat) := by
  let j := i.modNat
  let e := i.divNat
  let p := solved n m q + n*j.val
  have room := space.output
  unfold result at room
  have small : caps n m q+m ≤ solved n m q := by unfold solved inv start; omega
  have bound : 1+m ≤ caps n m q ∧ COO.columns m+m ≤ caps n m q ∧
      COO.weights m+m ≤ caps n m q := by
    unfold caps data COO.height COO.weights COO.columns; omega
  have nf : n < 2^w := by
    have := space.solve; unfold Elimination.scratch at this; omega
  have row (k : Fin n) : p+k.val < 2^w ∧ s.mem (p+k.val) = .inr (Y j k) := by
    unfold p
    rw [Nat.add_assoc, Nat.add_comm (n*j.val)]
    exact ⟨by have := offset_lt j k; omega,cell values j k⟩
  have pf := (row (G.src e)).1
  unfold p at pf
  have hi : i.val < 2^w := by omega
  have pos : 0 < q := Nat.zero_lt_of_lt j.isLt
  unfold fetch
  refine ⟨_,thenDo 18 (exec_wordMod idx h.count hi space.rows pos) <|
    thenDo 17 (exec_wordMul (i := n) (j := j.val) (by exact h.dim) rfl nf
      (j.isLt.trans space.rows) (by omega)) <|
    thenDo 16 (exec_wordAdd (u := solved n m q) (v := n*j.val) (by exact h.base) rfl (by omega)) <|
    thenDo 15 (exec_wordDiv (i := i.val) (j := q) (by exact idx) (by exact h.count) hi space.rows pos) <|
    thenDo 13 (exec_loadWordAt (a := 1) (i := e.val) (j := (G.src e).val)
      (by exact h.rows) rfl (by omega) (by omega) (edges.row e)) <|
    thenDo 11 (exec_loadFieldAt (a := p) (i := (G.src e).val) rfl rfl
      (row (G.src e)).1 (row (G.src e)).2) <|
    thenDo 9 (exec_loadWordAt (a := COO.columns m) (i := e.val) (j := (G.dst e).val)
      (by exact h.cols) rfl (by omega) (by omega) (edges.col e)) <|
    thenDo 7 (exec_loadFieldAt (a := p) (i := (G.dst e).val) rfl rfl
      (row (G.dst e)).1 (row (G.dst e)).2) <|
    thenDo 6 (exec_sub (x := Y j (G.src e)) (y := Y j (G.dst e)) rfl rfl) <|
    thenDo 4 (exec_loadFieldAt (a := COO.weights m) (i := e.val)
      (by exact h.weights) rfl (by omega) (edges.weight e)) <|
    thenDo 3 (exec_mul (x := G.weight e) (y := Y j (G.src e)-Y j (G.dst e)) rfl rfl) <|
    thenDo 1 (exec_loadFieldAt (a := caps n m q) (i := e.val)
      (by exact h.cap) rfl (by omega) (cap e)) (exec_add (x := c e) (y := c e) rfl rfl),rfl,rfl⟩

theorem sample_spec (space : Space n m q w) (h : Args n m q s)
    (edges : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords)
    (cap : Holds s (caps n m q) c) (values : Holds s (solved n m q) (flat Y))
    (i : Fin (m*q)) (idx : s.regs 3 = .inl i.val) :
    ∃ t, Exec w readSample s t 26 ∧ t.regs 8 = .inr (flat (readings G Y c) i) ∧
      t.regs 3 = .inl i.val ∧ Keep s t ∧ t.mem = s.mem := by
  obtain ⟨d,get,val,den⟩ := fetch_spec space h edges cap values i idx
  obtain ⟨e,div,x,_,_⟩ := checkedDiv_spec (flag := 10) w val den (by decide) (by decide)
  let y := G.flux (Y i.modNat) i.divNat / (c i.divNat + c i.divNat)
  have neg := exec_neg (dst := 9) (w := w) x
  obtain ⟨t,comp,v,_⟩ := takeMax_spec (s := e.set 9 (.inr (-y))) (a := 8) (b := 9)
    (x := y) (y := -y) w (by exact x) rfl
  have run : Exec w readSample s t 26 := get.seq (div.seq (neg.seq comp))
  have f := Frame.scratch run.within {j | 8 ≤ j.val ∧ j.val ≤ 11} (by decide)
  rw [← abs_eq_max_neg] at v
  refine ⟨_,run,v,(f.reg 3 (by decide)).trans idx,?_,funext (fun _ => f.mem _ (by simp))⟩
  exact fun j hj => f.reg _ (by simp only [Set.mem_ofPred_eq]; have := hj.2; omega)

end
end GraphAlgorithms.Electrical.Probe

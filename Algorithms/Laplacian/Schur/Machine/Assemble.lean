import Algorithms.Laplacian.Schur.Machine.Return

/-!
# Materializing the recursive Schur preconditioner

A downward loop builds the elimination frames. The scalar inverse
starts the return pass, which stops when it reaches the original base.
Both loops use fixed code at all depths. Their time bounds are cubic
and all addresses and word operands fit in a quadratic region.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p q root : ℕ} {s t : D} {A : Mat n}

private def scalarInverse : Block :=
  .seq (.op (.load 9 6)) <| .seq (.op (.const 8 (.rational 1))) <|
  .seq (checkedDiv 8 9 11) (storeAt 8 10 6 1)

private theorem scalarInverse_spec {A : Mat 1} (h : Base 1 p s)
    (data : Holds s p (Dense.flat A)) (room : stackEnd p 1 < 2^w) :
    ∃ t, Exec w scalarInverse s t 8 ∧ Base 1 p t ∧
      Holds t (tmp p 1) (Dense.flat (Halving.dense A)) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < tmp p 1 ∨ stackEnd p 1 ≤ j → t.mem j = s.mem j) := by
  have cell : s.mem p = .inr (A 0 0) := Dense.cell data 0 0
  unfold stackEnd at room
  let d := (s.set 9 (.inr (A 0 0))).set 8 (.inr 1)
  obtain ⟨e,go,out,_,keep⟩ := checkedDiv_spec (s := d) (a := 8) (b := 9) (flag := 11)
    (x := (1:ℝ)) (y := A 0 0) w rfl rfl (by decide) (by decide)
  have put := exec_storeFieldAt (tmp := 10) ((keep.reg 6 (by simp)).trans h.src)
    ((keep.reg 1 (by simp)).trans h.one) (by omega : p+1 < 2^w) (by decide) out
  refine ⟨_,(exec_read h.src cell (by omega) rfl).seq (exec_one.seq (go.seq put)),
    ⟨⟨(keep.reg 1 (by simp)).trans h.one,(keep.reg 2 (by simp)).trans h.len⟩,
      (keep.reg 6 (by simp)).trans h.src,(keep.reg 14 (by simp)).trans h.dim⟩,?_,
    keep.reg 0 (by simp),keep.reg 15 (by simp),?_⟩
  · intro i
    have hi : i = finProdFinEquiv ((0 : Fin 1),(0 : Fin 1)) := Fin.ext (by omega)
    rw [hi,Dense.flat_apply,Halving.leaf]
    exact Function.update_self ..
  intro j hj
  unfold tmp stackEnd at hj
  exact (Function.update_of_ne (by omega : j ≠ p+1) _ _).trans (congrFun keep.mem_eq j)

private def ascend : Block := .loop (belowLength 15 6) popLevel

private theorem budget (many : 2 ≤ n) (A : Mat n) :
    128*(n/2)^3 + popTime n (editCount A)+2 ≤ 128*n^3 := by
  have lo : 2*(n/2) ≤ n := by omega
  have ss := Nat.pow_le_pow_left lo 3
  rw [mul_pow] at ss
  have sq := Nat.mul_le_mul lo lo
  rw [mul_mul_mul_comm] at sq
  have a := Nat.mul_le_mul_right n many
  have b := Nat.mul_le_mul_right (n*n) many
  have t := Nat.mul_le_mul_left n sq
  have k := Nat.mul_le_mul_left n lo
  have z := Nat.mul_le_mul_left n (show editCount A ≤ n*n from edits_fit A)
  have eq (k : ℕ) : productsTime k = 6+3*(11+4*k+k*k*14) := by
    let t := 1+(1+((4*k+k*k*14+7)+2))
    change 6+(t+(t+t)) = _
    unfold t
    omega
  unfold popTime makeTime diagonalTime
  rw [eq]
  nlinarith only [many,a,b,t,k,z,ss]

private theorem Stack.original {p q : ℕ} {s : D} (h : Stack p A q s) :
    Holds s p (Dense.flat A) := by
  cases h with
  | leaf h => exact h
  | node _ h _ _ => exact h

/-- A prefix of the same return loop can be executed from any depth.
At a nonroot level the continuation consumes its parent frame. -/
private def PrefixUp (w T : ℕ) (x y : D) :=
  ∀ (t : D) (c : ℕ), ExecWithin w ascend y t c → ExecWithin w ascend x t (T+c)

private theorem up_spec (stack : Stack p A q s) (start : Base 1 q s)
    (addr : s.regs 15 = .inl root) (lo : root ≤ p) (room : stackEnd p n < 2^w) :
    ∃ d t, Exec w scalarInverse s d 8 ∧ PrefixUp w (128*n^3) d t ∧
      Base n p t ∧ Holds t (tmp p n) (Dense.flat (Halving.dense A)) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = .inl root ∧
      (∀ j, j < tmp p n ∨ stackEnd p n ≤ j → t.mem j = s.mem j) := by
  induction stack with
  | leaf data =>
    obtain ⟨d,run,ptr,out,z,b,f⟩ := scalarInverse_spec start data room
    exact ⟨d,d,run,fun t c h => h.mono (by omega),ptr,out,z,b.trans addr,f⟩
  | @node n p q A s many data save tail ih =>
    have eq := nextBase_eq p n
    have childRoom := smaller_room (p := p) many
    have lower : tmp p n ≤ nextBase p n := by unfold tmp; omega
    have high : nextBase p n ≤ tmp (nextBase p n) (n/2) := Nat.le_add_right ..
    obtain ⟨d,e,first,up,ptr,mat,z,b,f⟩ := ih start addr (by omega) (childRoom.trans_lt room)
    have stored : Resident (tmp p n) (modelAt A many) e := by
      refine ⟨save.keep (fun j hj => f _ (.inl (hj.trans_le high))),?_,mat⟩
      intro i
      exact (f _ (.inl (show nextBase p n+i.val < tmp (nextBase p n) (n/2)
        by unfold tmp; omega))).trans (tail.original i)
    obtain ⟨t,run,h,out,z',b',rest⟩ := popLevel_spec many ptr stored room
    refine ⟨d,t,first,?_,h,out,z'.trans z,b'.trans b,fun j hj =>
      (rest j hj).trans (f _ (hj.imp (fun a => a.trans_le (lower.trans high))
        (fun c => childRoom.trans c)))⟩
    intro u c last
    have fit : nextBase p n < 2^w := (Nat.le_add_right _ _).trans_lt (childRoom.trans_lt room)
    have lt : root < nextBase p n := by omega
    have guard : (belowLength 15 6).eval w e = some true :=
      (wordLt_eval (lt.trans fit) fit b ptr.src).trans (by simp [lt])
    have step := Cslib.Program.ExecWithin.loop_iter guard run last
    have paid := budget many (modelAt A many)
    exact (up _ _ step).mono (by omega)

private def compute : Block := .seq buildStack <| .seq scalarInverse ascend

private theorem compute_spec (net : Network A) (pos : 0 < n)
    (args : Base n p s) (addr : s.regs 15 = .inl p) (data : Holds s p (Dense.flat A))
    (room : stackEnd p n < 2^w) :
    ∃ t, ExecWithin w compute s t (224*n^3+12) ∧ Base n p t ∧
      Holds t (tmp p n) (Dense.flat (Halving.dense A)) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = .inl p ∧
      (∀ j, j < tmp p n ∨ stackEnd p n ≤ j → t.mem j = s.mem j) := by
  obtain ⟨q,e,run,stack,start,z,b,f⟩ := buildStack_spec net pos args data room
  obtain ⟨d,t,init,up,ptr,out,z',b',g⟩ := up_spec stack start (b.trans addr) le_rfl room
  have fit : p < 2^w := (Nat.le_add_right ..).trans_lt room
  have last : ExecWithin w ascend t t 2 :=
    .loop_exit ((wordLt_eval fit fit b' ptr.src).trans (by simp))
  exact ⟨_,(run.seq (init.within.seq (up _ _ last))).mono (by omega),
    ptr,out,z'.trans z,b',fun j hj => (g j hj).trans (f j hj)⟩

def materialize : Block :=
  .seq (.op (.copy 15 6)) (.branch (belowLength 14 1) .skip compute)

/-- Compile the whole halving chain into one dense preconditioner. For
an empty matrix the program takes the empty branch without a load. -/
theorem materialize_spec (net : Network A) (args : Base n p s)
    (data : Holds s p (Dense.flat A)) (room : stackEnd p n < 2^w) (wide : 1 < 2^w) :
    ∃ t, ExecWithin w materialize s t (224*n^3+15) ∧ Base n p t ∧
      Holds t p (Dense.flat A) ∧ Holds t (tmp p n) (Dense.flat (Halving.dense A)) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = .inl p ∧
      (∀ j, j < tmp p n ∨ stackEnd p n ≤ j → t.mem j = s.mem j) := by
  have cap : p < 2^w := (Nat.le_add_right ..).trans_lt room
  have fit := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by unfold stackEnd at room; omega)
  have copy := exec_copy (dst := 15) args.src cap
  let d := s.set 15 (.inl p)
  have ptr : Base n p d := ⟨⟨args.one,args.len⟩,args.src,args.dim⟩
  have test := wordLt_eval fit wide ptr.dim ptr.one
  by_cases pos : 0 < n
  · obtain ⟨t,run,h,out,z,b,f⟩ := compute_spec net pos ptr rfl data room
    have exit : ExecWithin w (.branch (belowLength 14 1) .skip compute) d t (224*n^3+12+2) :=
      run.branch_neg (test.trans (by simp [show ¬n < 1 by omega]))
    exact ⟨_,(copy.within.seq exit).mono (by omega),h,
      fun i => (f _ (.inl (by unfold tmp; omega))).trans (data i),out,z,b,f⟩
  have eq : n = 0 := by omega
  subst n
  have empty : ExecWithin w (.branch (belowLength 14 1) .skip compute) d d 1 :=
    .branch_pos (test.trans (by simp)) .skip
  exact ⟨_,(copy.within.seq empty).mono (by omega),ptr,data,
    fun i => Fin.elim0 i,rfl,rfl,fun _ _ => rfl⟩

end GraphAlgorithms.Schur.Machine

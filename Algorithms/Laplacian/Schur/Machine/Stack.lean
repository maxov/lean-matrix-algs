import Algorithms.Laplacian.Schur.Machine.Trim
import Algorithms.Laplacian.Schur.Machine.Half

/-!
# Stack construction for recursive Schur preconditioning

A single program works at every dimension. Each iteration keeps its
original matrix, trims a copy, eliminates the last half, and continues
on the leading Schur complement. One surviving vertex ends the loop.
A return pass can read the saved metadata in reverse order.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p q : ℕ} {s t : D} {A : Mat n}

abbrev nextBase (p n : ℕ) := child (tmp p n) n
abbrev modelAt (A : Mat n) (h : 2 ≤ n) := Spokes.trim A ⟨0,by omega⟩
abbrev stackEnd (p n : ℕ) := p+16*(n*n)

theorem nextBase_eq (p n : ℕ) : nextBase p n = p+6*(n*n)+2*n+7 := by
  unfold nextBase child limit vals cols rows finish column tmp
  omega

theorem smaller_room (many : 2 ≤ n) : stackEnd (nextBase p n) (n/2) ≤ stackEnd p n := by
  have lo : 2*(n/2) ≤ n := by omega
  have quarter := Nat.mul_le_mul lo lo
  rw [mul_mul_mul_comm] at quarter
  have nn := Nat.mul_le_mul_right n many
  unfold stackEnd
  rw [nextBase_eq]
  omega

inductive Stack : {n : ℕ} → ℕ → Mat n → ℕ → D → Prop where
  | leaf {p : ℕ} {s : D} {A : Mat 1} (data : Holds s p (Dense.flat A)) : Stack p A p s
  | node {n p q : ℕ} {A : Mat n} {s : D} (many : 2 ≤ n) (data : Holds s p (Dense.flat A))
      (saved : Stored (tmp p n) (modelAt A many) s)
      (tail : Stack (nextBase p n) (smaller (modelAt A many)) q s) :
      Stack p A q s

def pushLevel : Block :=
  .seq trim <| .seq reduce <| .seq (.op (.copy 6 4)) (.op (.copy 14 12))

def pushTime (n : ℕ) := 52*(n*n)+16+((halfTime n+downTime n)+2)

theorem pushLevel_spec (net : Network A) (many : 2 ≤ n) (args : Base n p s)
    (data : Holds s p (Dense.flat A)) (room : stackEnd p n < 2^w) :
    ∃ d, ExecWithin w pushLevel s d (pushTime n) ∧ Base (n/2) (nextBase p n) d ∧
      Stored (tmp p n) (modelAt A many) d ∧
      Holds d (nextBase p n) (Dense.flat (smaller (modelAt A many))) ∧
      d.regs 0 = s.regs 0 ∧ d.regs 15 = s.regs 15 ∧
      (∀ j, j < tmp p n ∨ stackEnd p n ≤ j → d.mem j = s.mem j) := by
  have lower := nextBase_eq p n
  have bound := smaller_room (p := p) many
  unfold stackEnd at bound room
  have hi : childEnd (tmp p n) n < 2^w := by
    change nextBase p n+n/2*(n/2) < 2^w
    omega
  obtain ⟨d,init,mat,h,f,z,b⟩ := trim_spec net many args data
    (by unfold column tmp; omega : column p n < 2^w)
  obtain ⟨e,run,save,new,loc,idx,len,z',b',g⟩ := reduce_spec
    (Spokes.network _ net) h mat hi
  have next := exec_copy (dst := 6) loc (by unfold childEnd at hi; omega :
    child (tmp p n) n < 2^w)
  have fit := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by omega)
  have size := exec_copy (s := e.set 6 (.inl (nextBase p n)))
    (a := 12) (dst := 14) (n := n/2) idx (by omega : n/2 < 2^w)
  refine ⟨_,init.within.seq (run.seq (next.seq size).within),⟨⟨len.one,len.len⟩,rfl,rfl⟩,
    save.keep (fun _ _ => rfl),new,z'.trans z,b'.trans b,?_⟩
  intro j hj
  have endEq : childEnd (tmp p n) n = nextBase p n+n/2*(n/2) := rfl
  have low : tmp p n = p+n*n := rfl
  unfold stackEnd at hj
  exact (g j (by omega)).trans (f j (by omega))

def buildStack : Block := .loop (belowLength 1 14) pushLevel

private theorem buildTime (many : 2 ≤ n) :
    pushTime n + (96*(n/2)^3+2)+2 ≤ 96*n^3+2 := by
  have lo : 2*(n/2) ≤ n := by omega
  have ss := Nat.pow_le_pow_left lo 3
  rw [mul_pow] at ss
  have sq := Nat.mul_le_mul lo lo
  rw [mul_mul_mul_comm] at sq
  have a := Nat.mul_le_mul_right n many
  have b := Nat.mul_le_mul_right (n*n) many
  have step := Nat.mul_le_mul_right (stageTime n+2) (Nat.sub_le n (n/2))
  unfold pushTime halfTime downTime stageTime at *
  nlinarith

/-- A fixed 24-register program. Its input matrix remains intact, and
its terminal cursor points to the one-dimensional Schur complement. -/
theorem buildStack_spec (net : Network A) (pos : 0 < n) (args : Base n p s)
    (data : Holds s p (Dense.flat A)) (room : stackEnd p n < 2^w) :
    ∃ q t, ExecWithin w buildStack s t (96*n^3+2) ∧ Stack p A q t ∧
      Base 1 q t ∧ t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < tmp p n ∨ stackEnd p n ≤ j → t.mem j = s.mem j) := by
  induction n using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    have fit := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by unfold stackEnd at room; omega)
    have test := wordLt_eval (by omega : 1 < 2^w) fit args.one args.dim
    by_cases many : 2 ≤ n
    · obtain ⟨d,run,base,info,mat,z,b,f⟩ := pushLevel_spec net many args data room
      have cap := smaller_room (p := p) many
      have next : Network (smaller (modelAt A many)) :=
        Partial.network _ _ (Spokes.network _ net)
      obtain ⟨q,t,tail,done,ptr,z',b',g⟩ := ih (n/2) (by omega) next (by omega)
        base mat (cap.trans_lt room)
      have low : tmp p n ≤ nextBase p n := by rw [nextBase_eq]; unfold tmp; omega
      have pre : nextBase p n ≤ tmp (nextBase p n) (n/2) := Nat.le_add_right _ _
      have keep (j : ℕ) (hj : j < nextBase p n) := g j (.inl (hj.trans_le pre))
      have label : (belowLength 1 14).eval w s = some true := test.trans (by simp [show 1 < n by omega])
      refine ⟨q,t,(Cslib.Program.ExecWithin.loop_iter label run tail).mono (buildTime many),
        .node many ?_ (info.keep keep) done,ptr,z'.trans z,b'.trans b,
        fun j hj => (g _ (by omega)).trans (f _ hj)⟩
      intro i
      have old : p+i.val < tmp p n := by unfold tmp; omega
      exact (keep _ (old.trans_le low)).trans ((f _ (.inl old)).trans (data i))
    have hn : n = 1 := by omega
    subst n
    have exit : ExecWithin w buildStack s s 2 := .loop_exit (test.trans (by simp))
    exact ⟨p,s,exit.mono (by omega),.leaf data,args,rfl,rfl,fun _ _ => rfl⟩

end GraphAlgorithms.Schur.Machine

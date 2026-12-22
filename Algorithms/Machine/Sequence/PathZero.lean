module
public import Algorithms.Machine.Algebraic.Equality
public import Algorithms.Machine.Sequence.PathEdges

/-! Return a zero minimum’s leaf and its successor. Skip the field comparison if the prefix was empty. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}
variable {k : ℝ} {A : Shelf α}

def noKey : Code real 40 := .seq (.op (.copy 16 0)) (.op (.copy 18 0))

def zeroLookup (i : Fin 40) : Code real 40 :=
  .branch (belowLength 0 33)
    (.seq (.op (.const 3 (.rational 0))) <| .branch (.test .eq ![i,3])
      (.seq (.op (.copy 16 33)) follow) noKey)
    noKey

theorem Live.noKey_run (live : Live w b a A s p) :
    ∃ t, Exec w noKey s t 2 ∧ Live w b a A t p ∧ t.mem = s.mem ∧
      t.regs 16 = .inl 0 ∧ t.regs 18 = .inl 0 := by
  obtain ⟨g,ok,_⟩ := live.valid
  have zero : s.regs 0 = .inl 0 := ok.init.setup.zero
  have fit := Nat.two_pow_pos w
  refine ⟨_,(exec_copy zero fit).seq (exec_copy (n := 0) (by exact zero) fit),
    live.frame rfl ?_,rfl,rfl,rfl⟩
  intro i hi
  simp [Data.set,show i ≠ 16 by omega,show i ≠ 18 by omega]

theorem Live.zeroLookup_run {i : Fin 40} {next : α → Option α} {m : Option (α × ℝ)}
    (live : Live w b a A s p) (space : SpaceForLinks w b a p) (links : Links a p next s)
    (ans : answer a s i m) (ne : i ≠ 3) :
    ∃ t, ExecWithin w (zeroLookup i) s t 6 ∧ Live w b a A t p ∧ t.mem = s.mem ∧
      t.regs 16 = .inl (ref a (zeroKey m)) ∧
      t.regs 18 = .inl (ref a ((zeroKey m).bind next)) := by
  obtain ⟨g,ok,_⟩ := live.valid
  have zero : s.regs 0 = .inl 0 := ok.init.setup.zero
  cases m with
  | none =>
    have test := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w)
      zero (show s.regs 33 = .inl 0 from ans)
    obtain ⟨t,run,rest⟩ := live.noKey_run
    exact ⟨t,⟨4,by decide,.branch_neg (test.trans (by simp)) run⟩,rest⟩
  | some m =>
    obtain ⟨x,d⟩ := m
    obtain ⟨key,val⟩ := ans
    have bound : a.addr 0 x < 2^w := space.bound (some x)
    have pos : 0 < a.addr 0 x := a.positive.trans_le (Nat.le_add_right _ _)
    have test := (wordLt_eval (Nat.two_pow_pos w) bound zero key).trans
      (by simp [pos] : some (decide (0 < a.addr 0 x)) = some true)
    let u := s.set 3 (.inr 0)
    have ready := live.frame (t := u) rfl (fun n hn => by simp [u,Data.set,show n ≠ 3 by omega])
    have cond : (Cond.test (M := real) .eq ![i,3]).eval w u = some (decide (d = 0)) := by
      exact eq_eval w (by simp [u,Data.set,ne,val]) (by simp [u,Data.set])
    by_cases hd : d = 0
    · let y := u.set 16 (.inl (a.addr 0 x))
      have good := ready.frame (t := y) rfl (fun n hn => by simp [y,Data.set,show n ≠ 16 by omega])
      obtain ⟨t,e,st,parent,child,_,mem⟩ := follow_spec (v := x) good space (next := next) links rfl
      simp only [zeroKey,hd,ite_true,Option.bind_some]
      exact ⟨t,⟨6,by decide,.branch_pos test (exec_zero.seq (.branch_pos
        (cond.trans (by simp [hd])) ((exec_copy (by exact key) bound).seq e)))⟩,st,mem,child,parent⟩
    obtain ⟨t,run,rest⟩ := ready.noKey_run
    simp only [zeroKey,hd,ite_false,Option.bind_none]
    exact ⟨t,⟨6,by decide,.branch_pos test (exec_zero.seq (.branch_neg
      (cond.trans (by simp [hd])) run))⟩,rest⟩

end RAMLib.Algebraic.PathStore

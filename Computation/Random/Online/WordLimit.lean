module
public import Computation.Random.Online.Requests
public import Computation.Random.Online.WordTable

/-! Bounds on every path of nested word generation, including paths
that exhaust their clock inside a draw or fault in the continuation. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Flat Random
noncomputable section
variable {r n b w pc T p : ℕ} {s : Source} {program : Program r} {x : Data r}
    {wide : 2^1 < 2^w} {a : Fin 9 ↪ Fin r}

/-- A loop rule for worst-case query budgets with a continuation.
Each iteration may itself execute a randomized program. -/
theorem QueryLimit.loop {q : ℕ} {test : GenericRAM.Cond real r} {body : Block r}
    (place : Placed s program pc (.loop test body))
    (I : ℕ → Data r → Prop) (start : I 0 x)
    (guard : ∀ i z, I i z → test.eval s.width z = some (decide (i < n)))
    (update : ∀ (i : Fin n) z, I i.val z → ∀ U,
      (∀ y, I (i.val+1) y → QueryLimit (step s program) (pc+2+body.size,y) U) →
      QueryLimit (step s program) (pc+2,z) (q+U))
    (done : ∀ z, I n z → QueryLimit (step s program) (pc+(Block.loop test body).size,z) T) :
    QueryLimit (step s program) (pc,x) (q*n+T) := by
  suffices count : ∀ j i, i+j = n → ∀ z, I i z → QueryLimit (step s program) (pc,z) (q*j+T) by
    exact count n 0 (Nat.zero_add _) x start
  intro j
  induction j with
  | zero =>
    intro i eq z h
    rw [Nat.add_zero] at eq
    subst i
    rw [Nat.mul_zero,Nat.zero_add]
    exact chain (place.exit ((guard n z h).trans (by simp))) (done z h)
  | succ j ih =>
    intro i eq z h
    have lt : i < n := by omega
    rw [Nat.mul_succ,Nat.add_comm (q*j),Nat.add_assoc]
    refine next (place.enter ((guard i z h).trans (by simp [lt]))) ?_
    exact update ⟨i,lt⟩ z h _ (fun y hy => next place.back (ih (i+1) (by omega) y hy))

theorem Pack.sample_limit (place : Placed (Source.coin w wide) program pc (sample a))
    (one : x.regs (a 3) = .inl 1) (len : x.regs (a 8) = .inl b) (fit : 2^b < 2^w)
    (done : ∀ (u : Fin (2^b)) y, Fixed a x y → y.regs (a 4) = .inl u.val →
      QueryLimit (step (Source.coin w wide) program) (pc+(sample a).size,y) T) :
    QueryLimit (step (Source.coin w wide) program) (pc,x) (b+T) := by
  obtain ⟨d,go,init⟩ := reset_spec (a := a) (b := b) (x := x) wide
  refine QueryLimit.chain (place.left.cpu go) ?_
  rw [← Nat.one_mul b]
  refine QueryLimit.loop place.right (fun i z => ∃ t : Bits b, Prefix a x i t z)
    ⟨_,init⟩ ?_ ?_ ?_
  · rintro i z ⟨t,hz⟩
    have pos : b < 2^w := Nat.lt_two_pow_self.trans fit
    exact wordLt_eval (hz.le.trans_lt pos) pos hz.idx
      ((hz.reg (a 8) (by simp) (by simp) (by simp) (by simp)).trans len)
  · rintro i z ⟨t,hz⟩ U cont
    refine QueryLimit.draw place.right.body.left.request ?_
    intro bit
    obtain ⟨y,⟨k,_,run⟩,out⟩ := tick_spec one fit i t hz bit
    apply QueryLimit.chain (place.right.body.right.cpu run)
    simpa only [Block.size,Nat.add_assoc] using cont y ⟨_,out⟩
  rintro z ⟨t,hz⟩
  simpa only [sample,Block.batch,Block.size,Nat.add_assoc] using
    done (finFunctionFinEquiv t) z hz.toFixed hz.value

namespace WordTable

theorem fill_limit (h : Input w a p n b x)
    (place : Placed (Source.coin w wide) program pc (fill a))
    (done : ∀ t z, Prefix a p x n (n := n) (b := b) t z →
      QueryLimit (step (Source.coin w wide) program) (pc+(fill a).size,z) T) :
    QueryLimit (step (Source.coin w wide) program) (pc,x) (b*n+T) := by
  refine QueryLimit.loop place (fun i z => ∃ t : Words.Buffer n b, Prefix a p x i t z)
    ⟨fun _ => 0,Nat.zero_le _,h.idx,fun _ _ _ _ _ _ => rfl,
      fun _ no => (Nat.not_lt_zero _ no).elim,fun _ _ => rfl⟩ ?_ ?_ ?_
  · rintro i z ⟨t,hz⟩
    have room := h.room
    have le := hz.le
    exact wordLt_eval (by omega : i < 2^w) (by omega : n < 2^w) hz.idx
      ((hz.reg (a 1) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.len)
  · rintro i z ⟨t,hz⟩ U cont
    have unit := (hz.reg (a 3) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.one
    have len := (hz.reg (a 8) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.bits
    apply Pack.sample_limit place.body.left unit len h.fit
    intro d u fr val
    obtain ⟨y,⟨k,_,go⟩,ok⟩ := save h i t hz d fr val
    apply QueryLimit.chain (place.body.right.cpu go)
    simpa only [body,Block.size,Nat.add_assoc] using cont y ⟨_,ok⟩
  rintro z ⟨t,hz⟩
  exact done t z hz

theorem generate_limit (place : Placed (Source.coin w wide) program pc (generate a p n b))
    (room : p+n < 2^w) (fit : 2^b < 2^w)
    (done : ∀ (t : Words.Buffer n b) z, Written a p t x z →
      QueryLimit (step (Source.coin w wide) program) (pc+(generate a p n b).size,z) T) :
    QueryLimit (step (Source.coin w wide) program) (pc,x) (b*n+T) := by
  obtain ⟨y,go,input,mem,regs⟩ := args_spec (a := a) (x := x) wide room fit
  refine QueryLimit.chain (place.left.cpu go) (fill_limit input place.right ?_)
  intro t z hz
  simpa only [generate,Block.size,Nat.add_assoc] using done t z (written_of_prefix hz mem regs)

end WordTable
end
end RAMLib.Online

import Applications.Cut.Nonuniform.Mesh.Means
import Applications.Cut.Nonuniform.Mesh.Index

/-! Build both rows together. The working storage starts just after the last
distance, and the only writes are to the two current entries. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def emit : Block :=
  .seq (storeAt 23 15 4 3) <| .seq (storeAt 17 15 5 3) (.op (.alu .wordAdd 3 ![3,1]))

def buildStep : Block := .seq index (.seq mean emit)
def build : Block := .seq (.op (.const 3 (.word 0))) (.loop (belowLength 3 2) buildStep)

private def put (s : Scores.State) (i : Fin n) (y z : ℚ) : Scores.State :=
  (((((s.set 15 (.inl (keys n+i.val))).write (keys n+i.val) (.inr y)).set 15
    (.inl (inner n+i.val))).write (inner n+i.val) (.inr z)).set 3 (.inl (i.val+1)))

private theorem emit_spec (h : Ready s w d v r x) (i : Fin n) (idx : s.regs 3 = .inl i.val)
    {y z : ℚ} (hy : s.regs 23 = .inr y) (hz : s.regs 17 = .inr z) :
    Exec w emit s (put s i y z) 5 ∧ Ready (put s i y z) w d v r x ∧
      (put s i y z).mem (keys n+i.val) = .inr y ∧
      (put s i y z).mem (inner n+i.val) = .inr z ∧
      (∀ j, j < keys n ∨ inner n+n ≤ j → (put s i y z).mem j = s.mem j) ∧
      ∀ l : Fin n, l.val < i.val →
        (put s i y z).mem (keys n+l.val) = s.mem (keys n+l.val) ∧
        (put s i y z).mem (inner n+l.val) = s.mem (inner n+l.val) := by
  have room := h.room
  have before : keys n+n = inner n := rfl
  have mem (a : ℕ) (ha : a ≠ keys n+i.val) (hb : a ≠ inner n+i.val) :
      (put s i y z).mem a = s.mem a := by
    simp only [put,Data.set,Data.write,Function.update_of_ne hb,Function.update_of_ne ha]
  refine ⟨thenDo 3 (exec_storeFieldAt h.dest idx (by omega) (by decide) hy) <|
    thenDo 1 (exec_storeFieldAt (a := inner n) (i := i.val) (by exact h.next) (by exact idx)
      (by omega) (by decide) (by exact hz)) (exec_wordAdd (u := i.val) (v := 1)
        (by exact idx) (by exact h.one) (by omega)),
    ⟨⟨h.base,h.one,h.len,h.dest,h.next,h.unit,h.two,h.mat,h.src,h.atX,h.radius,h.bound,h.size,room,
      ⟨h.vec.fit,?_⟩,⟨h.dist.fit,?_⟩⟩,h.meshLen,h.delta⟩,?_,?_,?_,?_⟩
  · intro l
    have : 3+n+1+n*n = keys n := rfl
    exact (mem _ (by omega) (by omega)).trans (h.vec.cell l)
  · intro l
    have : table n+n*n = keys n := rfl
    exact (mem _ (by omega) (by omega)).trans (h.dist.cell l)
  · simp [put,Data.set,Data.write,Function.update_of_ne (show keys n+i.val ≠ inner n+i.val by omega)]
  · simp [put,Data.set,Data.write]
  · intro j hj
    exact mem j (by omega) (by omega)
  · intro l lt
    exact ⟨mem _ (by omega) (by omega),mem _ (by omega) (by omega)⟩

def buildCost (d : Fin n → Fin n → ℚ) (r : ℚ) (x : Fin n) :=
  1+(n*(indexCost d r x+(meanCost n+5)+2)+2)

theorem build_spec (h : Ready s w d v r x) :
    ∃ a, ExecWithin w build s a (buildCost d r x) ∧ a.regs 0 = .inl 0 ∧
      Compressed.Arrays a w (keys n) (inner n) (mesh d r) (positions d r x) (means d r v) ∧
      ∀ j, j < keys n ∨ inner n+n ≤ j → a.mem j = s.mem j := by
  have room := h.room
  let I (j : ℕ) (b : Scores.State) := Ready b w d v r x ∧ b.regs 3 = .inl j ∧
    (∀ k, k < keys n ∨ inner n+n ≤ k → b.mem k = s.mem k) ∧
    ∀ i : Fin n, i.val < j →
      b.mem (keys n+i.val) = .inr (positions d r x i : ℚ) ∧
      b.mem (inner n+i.val) = .inr (means d r v i)
  have init := exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)
  have base : I 0 (s.set 3 (.inl 0)) := ⟨h.keep (Frame.set ..) (by decide),rfl,fun _ _ => rfl,by simp⟩
  have iter (j : ℕ) (a : Scores.State) (inv : I j a) (lt : j < n) :
      ∃ b, ExecWithin w buildStep a b (indexCost d r x+(meanCost n+5)) ∧ I (j+1) b := by
    obtain ⟨live,atIndex,away,prev⟩ := inv
    let i : Fin n := ⟨j,lt⟩
    obtain ⟨b,pos,y,f⟩ := index_spec i live atIndex
    have idx := (f.reg 3 (by decide)).trans atIndex
    have hb := live.keep f (by decide)
    obtain ⟨c,avg,z,g⟩ := mean_spec i hb idx
    obtain ⟨write,ok,key,val,same,old⟩ := emit_spec (hb.keep g (by decide)) i
      ((g.reg 3 (by decide)).trans idx) ((g.reg 23 (by decide)).trans y) z
    refine ⟨_,pos.seq (avg.seq write.within),ok,rfl,?_,?_⟩
    · intro k hk
      rw [same k hk,g.mem_eq,f.mem_eq,away k hk]
    intro l hl
    by_cases e : l = i
    · subst l; exact ⟨key,val⟩
    have le : l.val < j := by
      have ne : l.val ≠ j := fun eq => e (Fin.ext eq)
      omega
    rw [(old l le).1,(old l le).2,g.mem_eq,f.mem_eq]
    exact prev l le
  obtain ⟨b,loop,live,_,away,out⟩ := scan 3 2 (show n < 2^w by omega) I
    (fun _ _ a => ⟨a.2.1,a.1.len⟩) base iter
  exact ⟨b,init.within.seq loop,live.base,⟨live.one,live.len,live.dest,live.next,
    live.meshLen,live.unit,live.two,⟨by unfold inner at room; omega,fun i => (out i i.isLt).1⟩,
    ⟨room,fun i => (out i i.isLt).2⟩⟩,away⟩

end SC.MeshRAM

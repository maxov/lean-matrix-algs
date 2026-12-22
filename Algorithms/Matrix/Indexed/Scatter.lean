import Algorithms.Matrix.Vector.Update

/-! Scatter-add on a contiguous vector. Each iteration computes its destination
and contribution once, then reads the current cell before adding. Repeated
indices are allowed. -/

namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p b : ℕ} {s : D} (index : Fin m → Fin n) (v : Vec m) (x : Vec n)

def scattered : Vec n := fun j => x j + ∑ i, if j = index i then v i else 0

private def partialSum (i : ℕ) : Vec n := fun j =>
  x j + ∑ k : Fin m, if k.val < i ∧ j = index k then v k else 0

private theorem partial_next (i : Fin m) (j : Fin n) :
    partialSum index v x (i.val+1) j =
      partialSum index v x i.val j + (if j = index i then v i else 0) := by
  unfold partialSum
  rw [add_assoc, ← Fintype.sum_ite_eq i (fun k => if j = index k then v k else 0),
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases eq : i = k
  · subst k; simp
  have : k.val ≠ i.val := fun e => eq (Fin.ext e.symm)
  simp [eq, show k.val < i.val + 1 ↔ k.val < i.val by omega]

def scatter (element : Block) : Block :=
  .seq (.op (.const 3 (.word 0))) <| .loop (belowLength 3 2) <| .seq element <|
  .seq (.op (.alu .wordAdd 10 ![4,9])) <| .seq (.op (.load 9 10)) <|
  .seq (.op (.alu .add 8 ![9,8])) <| .seq (.op (.store 10 8)) (.op (.alu .wordAdd 3 ![3,1]))

/-- Sequential scatter-add. The contribution may depend on the current
vector. This permits dependent edits in a triangular solve. -/
theorem scatterFold_spec (state : ℕ → Vec n)
    (startAt : state 0 = x)
    (advance : ∀ (i : Fin m) (j : Fin n), state (i.val+1) j =
      state i.val j + (if j = index i then v i else 0))
    {element : Block} (header : Bounds s m) (base : s.regs 4 = .inl p)
    (fit : m < 2^w) (room : p+n ≤ 2^w) (init : Holds s p x)
    (pure : readOnly element) (eval : ∀ (j : Fin m) d, Keep s d → Outside s d p n →
      Holds d p (state j.val) → d.regs 3 = .inl j.val →
      ∃ e, Exec w element d e b ∧ e.regs 9 = .inl (index j).val ∧
        e.regs 8 = .inr (v j) ∧ e.regs 3 = .inl j.val ∧ Keep d e ∧ e.mem = d.mem) :
    ∃ t, Exec w (scatter element) s t (1 + (m*(b+7)+2)) ∧
      Writes w (scatter element) s p n ∧
      Holds t p (state m) ∧ Keep s t ∧ Outside s t p n := by
  let I (i : ℕ) (d : D) := d.regs 3 = .inl i ∧ Holds d p (state i) ∧
    Keep s d ∧ Outside s d p n
  have start : I 0 (s.set 3 (.inl 0)) := by
    refine ⟨rfl, ?_, fun j hj => Function.update_of_ne hj.1 _ _, fun _ _ => rfl⟩
    rw [startAt]
    exact init
  let body : Block := .seq element <|
    .seq (.op (.alu .wordAdd 10 ![4,9])) <| .seq (.op (.load 9 10)) <|
    .seq (.op (.alu .add 8 ![9,8])) <| .seq (.op (.store 10 8)) (.op (.alu .wordAdd 3 ![3,1]))
  have step (i : ℕ) (d : D) (h : I i d) (hi : i < m) :
      ∃ t, Exec w body d t (b+5) ∧ Writes w body d p n ∧ I (i+1) t := by
    let j : Fin m := ⟨i, hi⟩
    obtain ⟨idx, data, keep, rest⟩ := h
    obtain ⟨e, run, dst, val, counter, preserved, mem⟩ := eval j d keep rest data idx
    have k := keep.trans preserved
    let a := p + (index j).val
    let y := state i (index j)
    have ha : a < 2^w := by unfold a; omega
    have addr := exec_wordAdd (dst := 10) ((k 4 (by decide)).trans base) dst ha
    have read := exec_read (s := e.set 10 (.inl a)) (addr := 10) (dst := 9) (v := .inr y)
      rfl ((congrFun mem a).trans (data (index j))) ha rfl
    let f := (e.set 10 (.inl a)).set 9 (.inr y)
    have add := exec_add (s := f) (dst := 8) (a := 9) (b := 8) (x := y) (y := v j) (w := w)
      rfl (by exact val)
    let g := f.set 8 (.inr (y + v j))
    have store := Exec.store (x := g) (k := w) (addr := 10) (src := 8) (a := a)
      (by change address w (.inl a : ℕ ⊕ ℝ) = some a; simp [address, ha]) rfl
    let u := g.write a (.inr (y + v j))
    have inc := exec_wordAdd (x := u) (dst := 3) (a := 3) (b := 1) (u := i) (v := 1)
      (by exact counter) (by exact (k 1 (by decide)).trans header.one) (by omega : i+1 < 2^w)
    refine ⟨u.set 3 (.inl (i+1)), run.seq (addr.seq (read.seq (add.seq (store.seq inc)))),
      ?_, rfl, ?_, ?_, ?_⟩
    · apply AtOps.seq run.within (WritesIn.read pure)
      apply AtOps.seq addr.within (WritesIn.read rfl)
      apply AtOps.seq read.within (WritesIn.read rfl)
      apply AtOps.seq add.within (WritesIn.read rfl)
      apply AtOps.seq store.within _ (WritesIn.read rfl)
      apply WritesIn.store (a := a)
      · change address w (.inl a : ℕ ⊕ ℝ) = some a
        simp [address,ha]
      · simp [a]
    · intro l
      rw [advance j]
      by_cases eq : l = index j
      · subst l; simp [u, Data.set, Data.write, a, y, j]
      · have ne : p + l.val ≠ a := fun h => eq (Fin.ext (Nat.add_left_cancel h))
        simp [u, g, f, Data.set, Data.write, Function.update_of_ne ne, mem, data l, eq, j]
    · intro l hl
      obtain ⟨h3,h8,h9,h10,_⟩ := protected_ne hl
      simp [u, g, f, Data.set, Data.write, h3, h8, h9, h10, k l hl]
    · intro l hl
      have ne : l ≠ a := by unfold a; omega
      simp [u, g, f, Data.set, Data.write, Function.update_of_ne ne, mem, rest l hl]
  have bounds (i : ℕ) (d : D) (h : I i d) :=
    And.intro h.1 ((h.2.2.1 2 (by decide)).trans header.len)
  obtain ⟨t,loop,_,data,keep,rest⟩ := scanExact (body := body) (b := b+5) 3 2 fit I bounds start
    (fun i d h hi => let ⟨e,r,_,a⟩ := step i d h hi; ⟨e,r,a⟩)
  have safe := writesScan (body := body) (b := b+5) (W := Set.Ico p (p+n)) 3 2 fit I bounds start
    (fun i d h hi => let ⟨e,r,g,a⟩ := step i d h hi; ⟨e,r.within,g,a⟩)
  refine ⟨t, (exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)).seq loop,
    AtOps.seq (exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)).within (WritesIn.read rfl) safe,
    data, keep, rest⟩

/-- The element reads any data guaranteed available after previous writes.
Register 9 receives the destination index and 8 the field contribution. -/
theorem scatter_spec {element : Block} (header : Bounds s m) (base : s.regs 4 = .inl p)
    (fit : m < 2^w) (room : p+n ≤ 2^w) (init : Holds s p x)
    (pure : readOnly element) (eval : ∀ (j : Fin m) d, Keep s d → Outside s d p n → d.regs 3 = .inl j.val →
      ∃ e, Exec w element d e b ∧ e.regs 9 = .inl (index j).val ∧
        e.regs 8 = .inr (v j) ∧ e.regs 3 = .inl j.val ∧ Keep d e ∧ e.mem = d.mem) :
    ∃ t, Exec w (scatter element) s t (1 + (m*(b+7)+2)) ∧
      Writes w (scatter element) s p n ∧
      Holds t p (scattered index v x) ∧ Keep s t ∧ Outside s t p n := by
  obtain ⟨t,run,safe,data,keep,rest⟩ := scatterFold_spec index v x
    (partialSum index v x) (by funext i; simp [partialSum]) (partial_next index v x)
    header base fit room init pure (fun j d k o _ => eval j d k o)
  refine ⟨t,run,safe,?_,keep,rest⟩
  intro j
  simpa [partialSum, scattered, Fin.isLt] using data j

/-- Clear an output buffer before accumulating contributions. The cursor in
13 ends immediately after the buffer, including for an empty scatter. -/
def zeroScatter (element : Block) : Block :=
  .seq (.op (.const 8 (.rational 0))) <| .seq (alloc 13 14 11 1 8) (scatter element)

theorem zeroScatter_spec {element : Block} {result : Vec m}
    (cur : s.regs 13 = .inl p) (rows : s.regs 14 = .inl m)
    (one : s.regs 1 = .inl 1) (room : p+m < 2^w)
    (accumulate : ∀ d : D, (∀ i ∉ ({8,13,11} : Set Reg), d.regs i = s.regs i) →
      Outside s d p m → Holds d p (0 : Vec m) →
      ∃ t, Exec w (scatter element) d t (1+(b+2)) ∧
        Writes w (scatter element) d p m ∧ Holds t p result ∧
        Keep d t ∧ Outside d t p m) :
    ∃ t, Exec w (zeroScatter element) s t (4*m + b + 7) ∧
      Writes w (zeroScatter element) s p m ∧ Holds t p result ∧
      t.regs 13 = .inl (p+m) ∧ Frame (M := real) {3,8,9,10,11,13} (Set.Ico p (p+m)) s t := by
  have clear := exec_zero (s := s) (w := w) (dst := 8)
  obtain ⟨d, run, initWrites, endPtr, _, zeros, frame⟩ := alloc_spec (s := s.set 8 (.inr 0))
    (ptr := 13) (len := 14) (limit := 11) (one := 1) (value := 8)
    (base := p) (n := m) (v := .inr 0) cur rows one rfl room rfl
    (by decide) (by decide) (by decide)
  have regs (l : Reg) (safe : l ∉ ({8,13,11} : Set Reg)) : d.regs l = s.regs l := by
    simp at safe
    exact (frame.reg l (by simp [safe])).trans (Function.update_of_ne safe.1 _ _)
  have rest : Outside s d p m := fun i hi => frame.mem i (by simp; omega)
  obtain ⟨t,exec,scatterWrites,out,keep,rest⟩ := accumulate d regs rest (fun i => zeros i i.isLt)
  refine ⟨t, by rw [show 4*m+b+7 = 1+(4*m+3+(1+(b+2))) by omega]; exact clear.seq (run.seq exec),
    AtOps.seq clear.within (WritesIn.read rfl) (AtOps.seq run.within initWrites scatterWrites), out,
    (keep 13 (by decide)).trans endPtr, ?_, ?_⟩
  · intro i hi
    simp at hi
    have ok : Protected i := by
      unfold Protected
      obtain ⟨a,b,c,d,e,_⟩ := hi
      exact ⟨a, by omega⟩
    exact (keep i ok).trans (regs i (by simp; tauto))
  · intro i hi
    exact (rest i (by simp at hi; omega)).trans (frame.mem i hi)

end
end MatrixAlgorithms.Kernel

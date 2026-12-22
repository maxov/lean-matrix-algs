module
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Array

/-! Read or write a fixed record with a moving cursor. Field values and
word addresses can occur in any order. The register list is static,
so no runtime tag tests or length checks are needed. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p : ℕ} {s : Data (model K less) r} {ptr one : Fin r}
    {vs : List (ℕ ⊕ K)}

def Packed (s : Data (model K less) r) : ℕ → List (ℕ ⊕ K) → Prop
  | _, [] => True
  | p, x::xs => s.mem p = x ∧ Packed s (p+1) xs

def Valid (w : ℕ) (vs : List (ℕ ⊕ K)) := ∀ v ∈ vs, admissible w v = true

omit [Field K] [DecidableEq K] in
theorem Valid.widen {k : ℕ} (h : Valid k vs) (le : 2^k ≤ 2^w) : Valid w vs := by
  intro v hv
  cases v with
  | inr => rfl
  | inl i => exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true (h _ hv) : i < 2^k) le)

omit [Field K] [DecidableEq K] in
theorem Valid.append {xs ys : List (ℕ ⊕ K)} (h : Valid w xs) (g : Valid w ys) :
    Valid w (xs ++ ys) :=
  fun v hv => (List.mem_append.mp hv).elim (h v) (g v)

def emit (ptr one : Fin r) : List (Fin r) → Code (model K less) r
  | [] => .skip
  | i::is => .seq (.op (.store ptr i)) <|
    .seq (.op (.alu .wordAdd ptr ![ptr,one])) (emit ptr one is)

def read (ptr one : Fin r) : List (Fin r) → Code (model K less) r
  | [] => .skip
  | i::is => .seq (.op (.load i ptr)) <|
    .seq (.op (.alu .wordAdd ptr ![ptr,one])) (read ptr one is)

theorem emit_spec (is : List (Fin r)) (hp : s.regs ptr = .inl p) (ho : s.regs one = .inl 1)
    (sep : one ≠ ptr) (free : ptr ∉ is) (fit : p+is.length < 2^w)
    (regs : is.map s.regs = vs) (valid : Valid w vs) :
    ∃ t, Exec w (emit ptr one is) s t (2*is.length) ∧
      t.regs ptr = .inl (p+is.length) ∧ Packed t p vs ∧
      (∀ j, j ≠ ptr → t.regs j = s.regs j) ∧
      ∀ j, j < p ∨ p+is.length ≤ j → t.mem j = s.mem j := by
  subst vs
  induction is generalizing p s with
  | nil => exact ⟨s, .skip,hp,trivial,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.length_cons] at fit
    have store := Exec.store (k := w) (x := s) (addr := ptr) (src := i) (a := p)
      (by simp [model,address,hp,show p < 2^w by omega])
      (valid _ (List.mem_cons_self ..))
    let d := (s.write p (s.regs i)).set ptr (.inl (p+1))
    have stable (j) (ne : j ≠ ptr) : d.regs j = s.regs j := by simp [d,Data.set,Data.write,ne]
    have eq : is.map d.regs = is.map s.regs :=
      List.map_congr_left (fun j h => stable j (by rintro rfl; exact free (.tail _ h)))
    obtain ⟨t,e,last,out,same,frame⟩ := ih (s := d) (p := p+1) (by simp [d,Data.set])
      ((stable one sep).trans ho) (fun h => free (.tail _ h)) (by omega)
      (by rw [eq]; exact fun x hx => valid x (.tail _ hx))
    rw [eq] at out
    rw [List.length_cons,show 2*(is.length+1) = 1+(1+2*is.length) by omega]
    refine ⟨t,store.seq ((exec_wordAdd (u := p) (v := 1) (by exact hp) (by exact ho)
      (by omega : p+1 < 2^w)).seq e),by rwa [show p+(is.length+1) = p+1+is.length by omega],
      ⟨(frame p (by omega)).trans ?_,out⟩,
      fun j hj => (same j hj).trans (stable j hj),?_⟩
    · simp [d,Data.set,Data.write]
    · intro j hj
      rw [frame j (by omega)]
      simp [d,Data.set,Data.write,show j ≠ p by omega]


theorem Packed.frame {t : Data (model K less) r} (h : Packed s p vs)
    (same : ∀ j, p ≤ j → j < p+vs.length → t.mem j = s.mem j) : Packed t p vs := by
  induction vs generalizing p with
  | nil => trivial
  | cons v vs ih =>
    rw [List.length_cons] at same
    exact ⟨(same p le_rfl (by omega)).trans h.1,ih h.2 (fun j hj hj' => same j (by omega) (by omega))⟩

theorem read_spec (is : List (Fin r)) (hp : s.regs ptr = .inl p) (ho : s.regs one = .inl 1)
    (sep : one ≠ ptr) (free : ptr ∉ is) (fixed : one ∉ is) (nd : is.Nodup)
    (fit : p+is.length < 2^w) (len : vs.length = is.length)
    (src : Packed s p vs) (valid : Valid w vs) :
    ∃ t, Exec w (read ptr one is) s t (2*is.length) ∧
      t.regs ptr = .inl (p+is.length) ∧ is.map t.regs = vs ∧
      (∀ j, j ≠ ptr → j ∉ is → t.regs j = s.regs j) ∧ t.mem = s.mem := by
  induction is generalizing p s vs with
  | nil =>
    have eq : vs = [] := List.eq_nil_of_length_eq_zero len
    exact ⟨s,.skip,hp,eq.symm,fun _ _ _ => rfl,rfl⟩
  | cons i is ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [List.length_cons] at fit
      simp only [List.mem_cons,not_or,List.nodup_cons,List.length_cons,Nat.succ.injEq] at free fixed nd len
      have load := exec_read (dst := i) (v := v) hp src.1 (by omega)
        (valid v (.head _))
      let d := (s.set i v).set ptr (.inl (p+1))
      have advance := exec_wordAdd (x := s.set i v) (dst := ptr) (a := ptr) (b := one)
        (u := p) (v := 1) (by simp [Data.set,free.1,hp]) (by simp [Data.set,fixed.1,ho])
        (by omega : p+1 < 2^w)
      obtain ⟨t,e,last,out,same,mem⟩ := ih (s := d) (p := p+1)
        (by simp [d,Data.set]) (by simp [d,Data.set,sep,fixed.1,ho]) free.2 fixed.2 nd.2
        (by omega) len (src.2.frame (fun _ _ _ => rfl)) (fun x hx => valid x (.tail _ hx))
      rw [List.length_cons,show 2*(is.length+1) = 1+(1+2*is.length) by omega]
      refine ⟨t,load.seq (advance.seq e),by rwa [show p+(is.length+1) = p+1+is.length by omega],
        ?_,?_,mem⟩
      · rw [List.map_cons,out,same i (Ne.symm free.1) nd.1]
        simp [d,Data.set,(Ne.symm free.1)]
      · intro j hj nj
        have ne : j ≠ i := by rintro rfl; exact nj (.head _)
        rw [same j hj (fun h => nj (.tail _ h))]
        simp [d,Data.set,hj,ne]

theorem unpack {args tail : List (ℕ ⊕ K)} {s : Data (model K less) r}
    (out : OutputsSlice s.mem p (args ++ tail)) :
    Packed s p args ∧ OutputsSlice s.mem (p+args.length) tail := by
  induction args generalizing p with
  | nil => exact ⟨trivial,out⟩
  | cons x xs ih =>
    rw [List.cons_append,outputsSlice_cons] at out
    obtain ⟨hd,tl⟩ := ih out.2
    rw [List.length_cons,show p+(xs.length+1) = p+1+xs.length by omega]
    exact ⟨⟨out.1,hd⟩,tl⟩

end RAMLib.Algebraic.Record

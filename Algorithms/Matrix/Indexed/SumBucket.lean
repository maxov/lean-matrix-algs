import Algorithms.Structures.Traversal.BucketFold
import Algorithms.Matrix.Indexed.Boundary

/-! Accumulate the weights of incident entries whose other endpoint
has a different owner. A missing owner uses the same sentinel as
the flat boundary scan. No directory entry or link is overwritten. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {V I : Type} {m n p w lo hi a : ℕ} {s : D} {e : V ≃ Fin m}
    {owner : V → Option (Fin n)} {x : V} {z : ℝ}

structure Running (e : V ≃ Fin m) (owner : V → Option (Fin n)) (p : ℕ) (x : V)
    (z : ℝ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  base : s.regs 5 = .inl p
  here : s.regs 20 = .inl (key (owner x))
  sum : s.regs 8 = .inr z
  data : Column s (fun v => p+(e v).val) (Sum.inl ∘ key) owner

def chargeOther : Block :=
  .seq (loadAt 22 21 5 12) (.branch (.test .wordEq ![20,22]) .skip (.op (.alu .add 8 ![8,13])))

def crossing (owner : V → Option (Fin n)) (x y : V) (c : ℝ) :=
  if owner x = owner y then 0 else c

theorem Running.charge {y : V} {c : ℝ} (h : Running e owner p x z s)
    (room : p+m ≤ 2^w) (fit : n < 2^w)
    (tag : s.regs 12 = .inl (e y).val) (cost : s.regs 13 = .inr c) :
    ∃ t, ExecWithin w chargeOther s t 5 ∧ Running e owner p x (z+crossing owner x y c) t ∧
      t.regs 10 = s.regs 10 ∧ t.mem = s.mem := by
  have read := exec_loadWordAt (tmp := 21) (dst := 22) h.base tag (by omega : p+(e y).val < 2^w)
    ((key_le (owner y)).trans_lt fit) (h.data y)
  let d := (s.set 21 (.inl (p+(e y).val))).set 22 (.inl (key (owner y)))
  have test := wordEq_eval (s := d) (a := 20) (b := 22)
    ((key_le (owner x)).trans_lt fit) ((key_le (owner y)).trans_lt fit) h.here rfl
  by_cases eq : owner x = owner y
  · rw [crossing,ite_eq_left eq,add_zero]
    have yes := test.trans (congrArg some (decide_eq_true (congrArg key eq)))
    exact ⟨d,⟨2+1,by decide,read.seq (.branch_pos yes .skip)⟩,
      ⟨h.zero,h.one,h.base,h.here,h.sum,h.data⟩,rfl,rfl⟩
  rw [crossing,ite_eq_right eq]
  have no := test.trans (congrArg some (decide_eq_false (key_inj.ne eq)))
  have add := exec_add (s := d) (a := 8) (b := 13) (dst := 8) (x := z) (y := c) (w := w) h.sum cost
  exact ⟨_,⟨2+3,le_rfl,read.seq (.branch_neg no add)⟩,
    ⟨h.zero,h.one,h.base,h.here,by simp [Data.set],h.data⟩,rfl,rfl⟩

def sumBucket : Block := BucketTable.fold 0 1 21 10 12 13 chargeOther

theorem sumBucket_spec {q : Buckets V I} {slot : I → ℕ} {next : I → Option I}
    {other : I → V} {wt : I → ℝ}
    (pool : BucketTable.Holds s (fun v => a+(e v).val) slot (fun i => (e (other i)).val) wt q next)
    (space : BucketTable.Space w lo hi (fun v => a+(e v).val) slot)
    (init : Running e owner p x z s) (room : p+m ≤ 2^w) (fit : n < 2^w)
    (head : s.regs 10 = .inl (BucketTable.addressOf slot (q x).head?)) :
    ∃ t, ExecWithin w sumBucket s t ((q x).length*13+2) ∧ t.mem = s.mem ∧
      t.regs 8 = .inr (z+((q x).map (fun i => crossing owner x (other i) (wt i))).sum) := by
  let f := fun i => crossing owner x (other i) (wt i)
  have eq (xs : List I) (acc : ℝ) :
      xs.foldl (fun r i => r+f i) acc = acc+(xs.map f).sum := by
    induction xs generalizing acc with
    | nil => simp
    | cons i xs ih => simp [ih,add_assoc]
  obtain ⟨t,go,result,_,mem⟩ := pool.fold (b := 5) space x 0 1 21 10 12 13 chargeOther
    (by decide) (fun i => by have : p+m ≤ 2^w := room; omega)
    (fun r i => r+f i) (Running e owner p x) (fun _ _ h => ⟨h.zero,h.one⟩)
    (by
      intro r d u h fr
      exact ⟨(fr.reg 0 (by decide)).trans h.zero,(fr.reg 1 (by decide)).trans h.one,
        (fr.reg 5 (by decide)).trans h.base,(fr.reg 20 (by decide)).trans h.here,
        (fr.reg 8 (by decide)).trans h.sum,h.data.keep (fun j => congrFun fr.mem_eq _)⟩)
    (fun _ _ _ h tag c => h.charge room fit tag c) init (pool.linked x) head
  rw [eq] at result
  exact ⟨t,go,mem,result.sum⟩


structure Directory (e : V ≃ Fin m) (a : ℕ) (q : Buckets V I) (other : I → V)
    (wt : I → ℝ) (w : ℕ) (s : D) : Prop where
  stored : ∃ lo hi slot next, BucketTable.Space w lo hi (fun v => a+(e v).val) slot ∧
    BucketTable.Holds s (fun v => a+(e v).val) slot (fun i => (e (other i)).val) wt q next

structure Sources (e : V ≃ Fin m) (owner : V → Option (Fin n)) (a p : ℕ)
    (q : Buckets V I) (other : I → V) (wt : I → ℝ) (w : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  base : s.regs 5 = .inl p
  dir : s.regs 9 = .inl a
  data : Column s (fun v => p+(e v).val) (Sum.inl ∘ key) owner
  directory : Directory e a q other wt w s

variable {q : Buckets V I} {other : I → V} {wt : I → ℝ}

theorem Sources.keep {t : D} (h : Sources e owner a p q other wt w s)
    (zero : t.regs 0 = s.regs 0) (one : t.regs 1 = s.regs 1)
    (base : t.regs 5 = s.regs 5) (dir : t.regs 9 = s.regs 9) (mem : t.mem = s.mem) :
    Sources e owner a p q other wt w t := by
  obtain ⟨lo,hi,slot,next,space,table⟩ := h.directory.stored
  exact ⟨zero.trans h.zero,one.trans h.one,base.trans h.base,dir.trans h.dir,
    h.data.keep (fun _ => congrFun mem _),
    ⟨lo,hi,slot,next,space,table.keep space (fun _ _ _ => congrFun mem _)⟩⟩

def sumRow : Block :=
  .seq (loadAt 20 21 5 4) (.seq (loadAt 10 21 9 4) sumBucket)

def rowCharge (q : Buckets V I) (other : I → V) (wt : I → ℝ) (owner : V → Option (Fin n))
    (x : V) := ((q x).map (fun i => crossing owner x (other i) (wt i))).sum

theorem Sources.sumRow (h : Sources e owner a p q other wt w s) (room : p+m ≤ 2^w) (fit : n < 2^w)
    (index : s.regs 4 = .inl (e x).val) (acc : s.regs 8 = .inr z) :
    ∃ t, ExecWithin w Boundary.sumRow s t ((q x).length*13+6) ∧ t.mem = s.mem ∧
      t.regs 8 = .inr (z+rowCharge q other wt owner x) := by
  obtain ⟨lo,hi,slot,next,space,table⟩ := h.directory.stored
  have label := exec_loadWordAt (tmp := 21) (dst := 20) h.base index (by omega : p+(e x).val < 2^w)
    ((key_le (owner x)).trans_lt fit) (h.data x)
  let d := (s.set 21 (.inl (p+(e x).val))).set 20 (.inl (key (owner x)))
  let ptr := BucketTable.addressOf slot (q x).head?
  have get := exec_loadWordAt (s := d) (base := 9) (index := 4) (tmp := 21) (dst := 10)
    (a := a) (i := (e x).val) h.dir index ((space.rows x).2.trans space.fit)
    (space.bound (q x).head?) (table.heads x)
  let u := (d.set 21 (.inl (a+(e x).val))).set 10 (.inl ptr)
  obtain ⟨t,run,mem,out⟩ := sumBucket_spec (s := u) (x := x)
    (table.keep space (fun _ _ _ => rfl)) space
    ⟨h.zero,h.one,h.base,rfl,acc,h.data⟩ room fit rfl
  exact ⟨t,(label.within.seq (get.within.seq run)).mono (by omega),mem,out⟩

end MatrixAlgorithms.Indexed.Boundary

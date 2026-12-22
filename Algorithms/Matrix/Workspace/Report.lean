import Algorithms.Machine.Record.Prepend
import Algorithms.Matrix.Workspace.Copy
import Algorithms.Matrix.Workspace.Return

/-! Export a scalar and two length-prefixed vectors. Prepend the first vector to the second in an intervening scratch page, leaving the second in place. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

abbrev reportEnc := encProd encReal (encProd vectorEnc vectorEnc)

def reportBlock : Block :=
  .seq (Record.prepend 4 1 [6]) <| .seq (.op (.alu .wordSub 4 ![4,2])) <|
    .seq (Kernel.copy 5) (Record.prepend 4 1 [7,2])

theorem reportBlock_spec {d : D} {l v : ℕ} {c : ℝ} {y : Vec m}
    (h : Bounds d n) (dest : d.regs 4 = .inl (v+2+n+1)) (src : d.regs 5 = .inl l)
    (len : d.regs 6 = .inl m) (tag : d.regs 7 = .inr c) (left : Holds d l x)
    (right : Holds d (v+2+n+1) y) (gap : l+n ≤ v+2) (fit : v+2+n+1+m < 2^w) :
    ∃ t, ExecWithin w reportBlock d t (10+7*n) ∧
      slice 4 reportEnc w (c,List.ofFn x,List.ofFn y) t ∧
      ∀ j, v+2+n+1 ≤ j → t.mem j = d.mem j := by
  let tail := List.ofFn (fun i => Sum.inr (α := ℕ) (y i))
  have data : OutputsSlice d.mem (v+2+n+1) tail := by
    intro i hi
    simpa [tail] using right ⟨i,by simpa [tail] using hi⟩
  have valid : Record.Valid w [.inl (β := ℝ) m] := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact decide_eq_true (by omega : m < 2^w)
  obtain ⟨d₁,write,ptr,out,e⟩ := Record.prepend_spec (p := v+2+n) (ptr := 4) [6] dest h.one
    (by decide) (by decide) (by simp; omega) (by simp [len]) valid data
  have sub := exec_wordSub (dst := 4) ptr ((e.reg _ (by decide)).trans h.len)
    (by omega : v+2+n < 2^w) (by omega)
  rw [Nat.add_sub_cancel] at sub
  let d₂ := d₁.set 4 (.inl (v+2))
  have first : Holds d₂ l x := fun i =>
    (e.mem _ (by simp; omega)).trans (left i)
  obtain ⟨d₃,copy,_,mask,keep,fr⟩ := Kernel.copy_spec (s := d₂) (src := 5)
    (z := fun i => Sum.inr (α := ℕ) (x i))
    ⟨(e.reg _ (by decide)).trans h.one,(e.reg _ (by decide)).trans h.len⟩
    (p := v+2) rfl ((e.reg _ (by decide)).trans src) (by decide)
    (by omega : n < 2^w) (by omega) (by omega) (.inl gap) first (fun _ => rfl)
  let head := List.ofFn (fun i => Sum.inr (α := ℕ) (x i))
  have data' : OutputsSlice d₃.mem (v+2) (head ++ .inl m :: tail) := by
    apply joinSlices
    · intro i hi; simpa [head] using mask ⟨i,by simpa [head] using hi⟩
    rw [show head.length = n by simp [head]]
    intro i hi
    exact (fr _ (.inr (by omega))).trans (out i hi)
  have good : Record.Valid w [.inr c,.inl n] := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl
    · rfl
    exact decide_eq_true (by omega : n < 2^w)
  have headAt : d₃.regs 4 = .inl (v+2) := keep _ (by decide)
  obtain ⟨t,last,ret,res,save⟩ := Record.prepend_spec (p := v) (ptr := 4) [7,2] headAt
    ((keep 1 (by decide)).trans (e.reg _ (by decide) |>.trans h.one))
    (by decide) (by decide) (by simp; omega) (by
      exact congrArg₂ List.cons ((keep 7 (by decide)).trans ((e.reg _ (by decide)).trans tag))
        (congrArg (fun a => [a]) ((keep 2 (by decide)).trans ((e.reg _ (by decide)).trans h.len))))
    good data'
  have high (j : ℕ) (le : v+2+n+1 ≤ j) : t.mem j = d.mem j :=
    (save.mem j (by simp; omega)).trans
      ((fr j (.inr (by omega))).trans (e.mem j (by simp; omega)))
  refine ⟨_,(write.seq (sub.seq (copy.seq last))).within.mono (by simp; omega),
    ⟨v,ret,by omega,?_,?_,?_⟩,high⟩
  · simp only [reportEnc,encProd_encode,encReal,encField_encode,List.length_append,
      List.length_cons,List.length_nil]
    rw [MatrixAlgorithms.vector_length x,MatrixAlgorithms.vector_length y]; omega
  · rw [reportEnc,encProd_encode,encProd_encode,vector_cells,vector_cells]; exact res
  rw [reportEnc,encProd_encode,encProd_encode,vector_cells,vector_cells]
  intro a ha
  change a ∈ [.inr c] ++ ((.inl n :: head) ++ .inl m :: tail) at ha
  simp only [head,tail,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn] at ha
  rcases ha with rfl|((rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩))
  · rfl
  · exact decide_eq_true (by omega : n < 2^w)
  · rfl
  · exact decide_eq_true (by omega : m < 2^w)
  rfl

def report (p q r : Slot) (i j : Page) : Program :=
  invokeWith [(1,33),(2,p),(4,slot j),(5,slot i),(6,q),(7,r)] reportBlock

theorem report_spec {c : ℝ} {y : Vec m} (h : Ready w a s)
    (nx : get s p = .inl n) (ny : get s q = .inl m) (tag : get s r = .inr c)
    (left : Stored a s i x) (right : Stored a s j y) (gap : i.val+1 < j.val) :
    ∃ t, ExecWithin w (report p q r i j) s t (16+7*n) ∧
      slice 4 reportEnc w (c,List.ofFn x,List.ofFn y) t ∧
      ∀ l, base a j ≤ l → t.mem l = s.mem l := by
  let v := base a j-(n+3)
  have nfit := left.size
  have mfit := right.size
  have wide := h.room j
  have apart : base a i+a+a ≤ base a j := by
    have le := Nat.mul_le_mul_right a gap
    change (i.val+1+1)*a ≤ j.val*a at le
    rw [Nat.succ_mul,Nat.succ_mul] at le
    unfold base; omega
  have eq : base a j = v+2+n+1 := by
    have : 64 ≤ base a i := Nat.le_add_right ..
    unfold v; omega
  obtain ⟨t,run,_,out⟩ := invokeWith_spec (r := 24)
    (P := fun t => slice 4 reportEnc w (c,List.ofFn x,List.ofFn y) t ∧
      ∀ l, base a j ≤ l → t.mem l = s.mem l)
    (args := [(1,33),(2,p),(4,slot j),(5,slot i),(6,q),(7,r)])
    (body := reportBlock) (cost := 10+7*n) h.valid
    (by simp only [List.map_cons,List.map_nil]; decide) (by
      intro d mem setup
      simp only [List.map_cons,List.map_nil,List.cons.injEq] at setup
      obtain ⟨inc,len,dest,src,num,flag,_⟩ := setup
      obtain ⟨t,go,res,save⟩ := reportBlock_spec (w := w) ⟨inc.trans h.one,len.trans nx⟩ ((dest.trans (h.ptr _)).trans (congrArg Sum.inl eq)) (src.trans (h.ptr _))
        (num.trans ny) (flag.trans tag) (fun l => (congrFun mem _).trans (left.data l))
        (fun l => by rw [← eq]; exact (congrFun mem _).trans (right.data l)) (by omega) (by omega)
      exact ⟨t,go,res,fun l hl => (save l (eq ▸ hl)).trans (congrFun mem _)⟩)
  exact ⟨_,run.mono (by simp; omega),out⟩

end
end MatrixAlgorithms.Workspace

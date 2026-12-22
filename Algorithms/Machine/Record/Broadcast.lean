module
public import Algorithms.Machine.Record.Transform
public import Algorithms.Machine.Record.Build

/-! Pair each entry of a nonempty list with its first entry. The
empty case performs no reads. Both field values and words are allowed. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p q : ℕ} {s : Data (model K less) r} {src one stop dst item tag : Fin r}
    {xs : List (ℕ ⊕ K)} {x : ℕ ⊕ K}

def repeatTag (src one stop dst item tag : Fin r) : Code (model K less) r :=
  .loop (belowLength src stop) (.seq (read src one [item]) (emit dst one [item,tag]))

def tagged (x : ℕ ⊕ K) (xs : List (ℕ ⊕ K)) := xs.flatMap (fun y => [y,x])

theorem repeatTag_spec (valid : Valid w xs) (val : admissible w x = true)
    (taggedValue : s.regs tag = x)
    (cur : s.regs src = .inl p) (limit : s.regs stop = .inl (p+xs.length))
    (unit : s.regs one = .inl 1) (out : s.regs dst = .inl q)
    (fit : p+xs.length < 2^w) (room : q+xs.length*2 < 2^w)
    (sep : p+xs.length ≤ q ∨ q+xs.length*2 ≤ p)
    (input : OutputsSlice s.mem p xs) (free : [src,one,stop,dst,item,tag].Nodup) :
    ∃ t, ExecWithin w (repeatTag src one stop dst item tag) s t (xs.length*8+2) ∧
      t.regs src = .inl (p+xs.length) ∧ t.regs dst = .inl (q+xs.length*2) ∧
      OutputsSlice t.mem q (tagged x xs) ∧
      ∀ j, j < q ∨ q+xs.length*2 ≤ j → t.mem j = s.mem j := by
  let ys := xs.attach
  let readOne := fun a : {a // a ∈ xs} => [a.val]
  let writePair := fun a : {a // a ∈ xs} => [a.val,x]
  let I := fun d : Data (model K less) r => d.regs one = .inl 1 ∧ d.regs tag = x
  have same : ys.flatMap readOne = xs := by
    have eq := List.flatMap_map (l := xs.attach) (f := Subtype.val)
      (g := fun y => [y])
    rw [List.attach_map_subtype_val] at eq
    simpa [ys,readOne] using eq.symm
  have data : ys.flatMap writePair = tagged x xs := by
    unfold tagged ys
    conv => rhs; rw [← List.attach_map_subtype_val xs]
    rw [List.flatMap_map]
  have len : (ys.flatMap writePair).length = xs.length*2 := by
    rw [cells_length (n := 2) writePair (fun _ => rfl),List.length_attach]
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  obtain ⟨t,go,_,last,_,endAt,arr,frame⟩ := transform_spec (w := w) (src := src) (last := stop)
    (dst := dst) (body := (read src one [item]).seq (emit dst one [item,tag])) (b := 6)
    (xs := ys) readOne writePair (fun _ => Nat.zero_lt_succ _) I (by
      rintro a i j d ⟨inc,label⟩ here fin dest bound space _ srcData
      have ok := valid a.val a.property
      obtain ⟨u,load,next,regs,keep,mem⟩ := read_spec (ptr := src) (one := one)
        [item] here inc (by grind) (by simp; grind) (by simp; grind) (by simp)
        (bound.trans_lt fit) (vs := [a.val]) rfl
        ⟨(outputsSlice_cons.mp srcData).1,trivial⟩ (by simpa [Valid])
      have label' := (keep tag (by grind) (by simp; grind)).trans label
      have inc' := (keep one (by grind) (by simp; grind)).trans inc
      have dst' := (keep dst (by grind) (by simp; grind)).trans dest
      have stop' := (keep stop (by grind) (by simp; grind)).trans fin
      simp only [List.map_cons,List.map_nil,List.cons.injEq] at regs
      obtain ⟨v,write,ptr,cells,k,fr⟩ := emit_spec [item,tag] dst' inc' (by grind)
        (by simp; grind) space (vs := [a.val,x]) (by simp [regs.1,label']) (by simp [Valid,ok,val])
      exact ⟨v,(load.seq write).within,⟨(k _ (by grind)).trans inc',(k _ (by grind)).trans label'⟩,
        (k _ (by grind)).trans next,(k _ (by grind)).trans stop',ptr,cells.slice,
        fun z hz => (fr z hz).trans (congrFun mem _)⟩)
    fit (by rw [len]; exact room) (by rw [same]) (by rw [len]; exact sep)
    ⟨unit,taggedValue⟩ cur limit out (by rw [same]; exact input)
  rw [len] at frame endAt
  rw [data] at arr
  rw [List.length_attach] at go
  exact ⟨t,go,last,endAt,arr,frame⟩

def broadcast (src one stop dst item tag : Fin r) : Code (model K less) r :=
  .branch (belowLength src stop)
    (.seq (.op (.load tag src)) (repeatTag src one stop dst item tag)) .skip

def withFirst (xs : List (ℕ ⊕ K)) := xs.flatMap (fun y => [y,xs.headD y])

theorem broadcast_spec (valid : Valid w xs)
    (cur : s.regs src = .inl p) (limit : s.regs stop = .inl (p+xs.length))
    (unit : s.regs one = .inl 1) (out : s.regs dst = .inl q)
    (fit : p+xs.length < 2^w) (room : q+xs.length*2 < 2^w)
    (sep : p+xs.length ≤ q ∨ q+xs.length*2 ≤ p)
    (input : OutputsSlice s.mem p xs) (free : [src,one,stop,dst,item,tag].Nodup) :
    ∃ t, ExecWithin w (broadcast src one stop dst item tag) s t (xs.length*8+4) ∧
      t.regs src = .inl (p+xs.length) ∧ t.regs dst = .inl (q+xs.length*2) ∧
      OutputsSlice t.mem q (withFirst xs) ∧
      ∀ j, j < q ∨ q+xs.length*2 ≤ j → t.mem j = s.mem j := by
  have test := wordLt_eval (by omega : p < 2^w) fit cur limit
  unfold broadcast
  cases xs with
  | nil =>
    exact ⟨s,⟨2,by simp,.branch_neg (n := 0) (test.trans (show _ = some false by simp)) .skip⟩,cur,out,
      fun _ h => by simp [withFirst] at h,fun _ _ => rfl⟩
  | cons x xs =>
    have v := valid x List.mem_cons_self
    have load := exec_read (dst := tag) cur (outputsSlice_cons.mp input).1 (by omega : p < 2^w) v
    have safe := Frame.set s tag x
    have nd := free
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨t,run,last,ptr,data,fr⟩ := repeatTag_spec (s := s.set tag x) (tag := tag)
      (src := src) (stop := stop) (one := one) (dst := dst) valid v (Function.update_self ..)
      ((safe.reg _ (by simp; grind only)).trans cur) ((safe.reg _ (by simp; grind only)).trans limit)
      ((safe.reg _ (by simp; grind only)).trans unit) ((safe.reg _ (by simp; grind only)).trans out)
      fit room sep input free
    refine ⟨t,?_,last,ptr,data,fr⟩
    have yes := test.trans (show _ = some true by simp)
    exact (Cslib.Program.ExecWithin.branch_pos yes (load.within.seq run)).mono (by omega)

end RAMLib.Algebraic.Record

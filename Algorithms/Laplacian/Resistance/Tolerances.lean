import Algorithms.Laplacian.Resistance.Compile
import Computation.Algebraic.Literal
import Computation.IntegerSearch.FieldLog

/-! Convert the two field tolerances to power-of-two words in place.
The first word is an upper bound on c/δ, the second on 1/ε. No rounding
instruction is needed. The setup time is logarithmic in both reciprocals. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request.Tolerances
open MatrixAlgorithms RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w r c : ℕ} {G : Graph n m} {s : D} {ε δ : ℝ}

def exponent (x : ℝ) := Nat.clog 2 ⌈x⌉₊
def round (x : ℝ) := 2^exponent x

theorem round_pos (x : ℝ) : 0 < round x := Nat.two_pow_pos _

theorem lower (x : ℝ) : x ≤ round x :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog Nat.one_lt_two _))

theorem upper {x : ℝ} (h : 1 ≤ x) : (round x : ℝ) < 2*x := by
  unfold round
  cases e : exponent x with
  | zero => norm_num; linarith
  | succ k =>
    have low : k < exponent x := by omega
    rw [exponent,Nat.lt_clog_iff_pow_lt Nat.one_lt_two,Nat.lt_ceil] at low
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ)]
    exact mul_lt_mul_of_pos_right low (by norm_num)

def input (G : Graph n m) (ε δ : ℝ) : Cells :=
  Edges.graphEnc.encode ⟨n,m,G⟩ ++ [.inr ε,.inr δ]

theorem input_fits (G : Graph n m) (hn : n < 2^w) (cap : COO.width m+2 < 2^w) :
    InputFits w (input G ε δ) := by
  refine ⟨by rw [input,List.length_append,graph_length]; exact cap.le,?_⟩
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact (Edges.graph_fits G hn (by omega)).2 z h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> rfl

def dims (n m c : ℕ) (ε δ : ℝ) : Dimensions := ⟨n,m,round (c/δ),round (1/ε)⟩

private def load (c : ℕ) : Block :=
  .seq COO.locate <| .seq (.op (.copy 0 2)) <| .seq (loadAt 4 6 12 1) <|
  .seq (.op (.load 5 12)) <| .seq (.op (.const 7 (.rational c))) <|
  .seq (.op (.alu .div 4 ![7,4])) <| .seq (.op (.const 7 (.rational 1)))
    (.op (.alu .div 5 ![7,5]))

private structure Header (n m : ℕ) (s : D) : Prop where
  edges : s.regs 0 = .inl m
  one : s.regs 1 = .inl 1
  base : s.regs 12 = .inl (COO.width m)
  next : s.regs 6 = .inl (COO.width m+1)
  dim : s.regs 14 = .inl (COO.height m)
  count : s.mem (COO.height m) = .inl n

private theorem load_spec (c : ℕ) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (input G ε δ)) (he : 0 < ε) (hd : 0 < δ)
    (cap : COO.width m+2 < 2^w) :
    ∃ t, Exec w (load c) s t 18 ∧ Header n m t ∧ t.mem = s.mem ∧
      t.regs 4 = .inr (c/δ) ∧ t.regs 5 = .inr (1/ε) := by
  obtain ⟨graph,last⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G⟩)
    (r := [.inr ε,.inr δ]) cells
  rw [graph_length,zero_add,outputsSlice_cons,outputsSlice_cons] at last
  obtain ⟨arr,num⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [.inl n]) graph
  rw [COO.triples_length,zero_add,outputsSlice_cons] at num
  obtain ⟨d,run,h,mem⟩ := COO.locate_spec zero (COO.unpack_arrays (A := G.coords) arr).1
    (by omega : COO.width m < 2^w)
  have hm : m < 2^w := by unfold COO.width COO.height at cap; omega
  refine ⟨_,run.seq <| thenDo 7 (exec_copy h.len hm) <|
    thenDo 5 (exec_loadFieldAt (a := COO.width m) (i := 1) (by exact h.w) (by exact h.one)
      (by omega) ((congrFun mem _).trans last.2.1)) <|
    thenDo 4 (exec_read (a := COO.width m) (v := .inr ε) (by exact h.w)
      ((congrFun mem _).trans last.1) (by omega) rfl) <|
    thenDo 3 (exec_rational w c) <| thenDo 2 (exec_div (x := ((c:ℚ):ℝ)) rfl rfl hd.ne') <|
    thenDo 1 exec_one (exec_div (x := 1) rfl rfl he.ne'),
    ⟨rfl,h.one,h.w,rfl,h.h,(congrFun mem _).trans num.1⟩,mem,?_,rfl⟩
  change Sum.inr (α := ℕ) (((c:ℚ):ℝ)/δ) = _
  simp

private def compute (arg dst : Reg) : Block :=
  .seq (fieldClog arg 1 7 8) (power2 8 1 7 dst)

private theorem compute_spec {arg dst : Reg} {x : ℝ} (h : Header n m s)
    (v : s.regs arg = .inr x) (fit : round x < 2^w) (a : arg ∉ ({8,7} : Set Reg))
    (safe : dst ∉ ({0,1,6,7,8,12,14} : Set Reg)) :
    ∃ t, Exec w (compute arg dst) s t (8*exponent x+8) ∧ Header n m t ∧
      t.regs dst = .inl (round x) ∧ Frame {7,8,dst} ∅ s t := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at safe
  obtain ⟨u,go,count,_,fr⟩ := fieldClog_spec (value := 7) (count := 8) v h.one
    (Nat.lt_two_pow_self.trans fit) (by decide) a (by decide)
  obtain ⟨t,up,_,out,last⟩ := power2_spec 7 dst count ((fr.reg 1 (by decide)).trans h.one)
    fit (by grind) (by grind) (by grind)
  have frame : Frame {7,8,dst} ∅ s t :=
    (fr.union last).mono (by intro j mem; simp at mem ⊢; tauto) (by simp)
  have other (j : Reg) (ne : j ∉ ({7,8,dst} : Set Reg)) := frame.reg j ne
  rw [show 8*exponent x+8 = (4*exponent x+4)+(4*exponent x+4) by omega]
  exact ⟨_,go.seq up,⟨(other 0 (by grind)).trans h.edges,(other 1 (by grind)).trans h.one,
    (other 12 (by grind)).trans h.base,(other 6 (by grind)).trans h.next,
    (other 14 (by grind)).trans h.dim,(frame.mem _ (by simp)).trans h.count⟩,out,frame⟩

private theorem convert_tail (xs : Cells) (a b x y : ℕ ⊕ ℝ) :
    Function.update (Function.update (fun i => (xs ++ [a,b]).getD i (.inl 0))
      xs.length x) (xs.length+1) y =
      (fun i => (xs ++ [x,y]).getD i (.inl 0)) := by
  funext i
  by_cases hi : i < xs.length
  · simp [Function.update_of_ne hi.ne,Function.update_of_ne (show i ≠ xs.length+1 by omega),
      List.getD,List.getElem?_append_left hi]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
  simp only [List.getD,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  match j with
  | 0 => simp
  | 1 => simp
  | j+2 => simp

private theorem store {i j : Reg} {a b : ℕ} (addr : s.regs i = .inl a)
    (val : s.regs j = .inl b) (fit : a < 2^w) (valid : b < 2^w) :
    Exec w (.op (.store i j)) s (s.write a (.inl b)) 1 := by
  rw [← val]
  exact Exec.store (by simp [real,model,address,addr,fit]) (by simp [real,model,admissible,val,valid])

def readParameters (c : ℕ) : Block :=
  .seq (load c) <| .seq (compute 4 2) <| .seq (compute 5 3) <|
  .seq (.op (.load 1 14)) <| .seq (.op (.store 12 2)) (.op (.store 6 3))

def cost (c : ℕ) (ε δ : ℝ) := 8*(exponent (c/δ)+exponent (1/ε))+37

theorem readParameters_spec (c : ℕ) (G : Graph n m) (he : 0 < ε) (hd : 0 < δ)
    (zero : s.regs 0 = .inl 0) (mem : s.mem = (initialState 32 (input G ε δ)).mem)
    (hn : n < 2^w) (cap : COO.width m+2 < 2^w)
    (hk : round (c/δ) < 2^w) (hy : round (1/ε) < 2^w) :
    let d := dims n m c ε δ
    ∃ t, Exec w (readParameters c) s t (cost c ε δ) ∧
      t.mem = (initialState 32 (request G d.K d.Y)).mem ∧
      ∀ i : Fin 4, t.regs (Registers.initial (by decide : 4 ≤ 24) i) =
        .inl (Dimensions.bank.args d i) := by
  have cells : OutputsSlice s.mem 0 (input G ε δ) := by rw [mem]; exact initial_slice _
  obtain ⟨a,get,ha,eq,confidence,accuracy⟩ := load_spec c zero cells he hd cap
  obtain ⟨b,exec,hb,key,fr⟩ := compute_spec (dst := 2) ha confidence hk (by decide) (by decide)
  obtain ⟨z,run,hz,out,keep⟩ := compute_spec (dst := 3) hb ((fr.reg 5 (by decide)).trans accuracy)
    hy (by decide) (by decide)
  have bound : COO.height m < 2^w := by unfold COO.width at cap; omega
  have kval := (keep.reg 2 (by decide)).trans key
  have after : z.mem = (initialState 32 (input G ε δ)).mem :=
    keep.mem_eq.trans (fr.mem_eq.trans (eq.trans mem))
  rw [show cost c ε δ = 18 + (8*exponent (c/δ)+8+(8*exponent (1/ε)+8+3))
    by unfold cost; omega]
  refine ⟨_,get.seq <| exec.seq <| run.seq <|
    thenDo 2 (exec_read hz.dim hz.count bound (decide_eq_true hn)) <|
    (store (a := COO.width m) (by exact hz.base) (by exact kval) (by omega) hk).seq
      (store (a := COO.width m+1) (by exact hz.next) (by exact out) (by omega) hy),?_,?_⟩
  · have same := convert_tail (Edges.graphEnc.encode ⟨n,m,G⟩)
      (.inr ε) (.inr δ) (.inl (round (c/δ))) (.inl (round (1/ε)))
    rw [graph_length] at same
    simp only [Data.write,Data.set,after]
    exact same
  intro i
  fin_cases i
  · exact hz.edges
  · rfl
  · exact kval
  exact out

def setup (le : 56 ≤ r) (c : ℕ) := Registers.rename (bankSlots le) (readParameters c)

theorem setup_spec (G : Graph n m) (le : 56 ≤ r) (c : ℕ) (he : 0 < ε) (hd : 0 < δ)
    (hn : n < 2^w) (cap : COO.width m+2 < 2^w)
    (hk : round (c/δ) < 2^w) (hy : round (1/ε) < 2^w) :
    let d := dims n m c ε δ
    ∃ t, Exec w (setup le c) (initialState r (input G ε δ)) t (cost c ε δ) ∧
      Parameters.Linked Dimensions.bank d (by omega : 32 ≤ r)
        (initialState 32 (request G d.K d.Y)) t := by
  exact loadBank (dims n m c ε δ) le (reader := readParameters c)
    (fun _ zero mem => readParameters_spec c G he hd zero mem hn cap hk hy)

end GraphAlgorithms.Graph.Resistance.Request.Tolerances

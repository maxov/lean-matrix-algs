import Algorithms.Graph.Electrical.Power.Test

namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m w p j k : ℕ} {s t : D} {G : Graph n m} {x y : Vec n}

theorem replace_rhs (data : stored G x s) (rest : Outside s t (COO.width m) n)
    (out : Holds t (COO.width m) y) : stored G y t := by
  obtain ⟨cells,_⟩ := MatrixAlgorithms.split (l := G.cells) (r := vectorEnc.encode (List.ofFn x)) data
  have len := (unpack data).2.2.1
  have eq : G.cells.length = COO.height m := COO.triples_length G.coords
  refine joinSlices (l := G.cells) (r := vectorEnc.encode (List.ofFn y)) (keepSlice cells ?_) ?_
  · intro i hi
    exact rest _ (by unfold COO.width; omega)
  rw [eq,zero_add]
  exact vector_slice.mpr ⟨(rest _ (by unfold COO.width; omega)).trans len,out⟩

structure Live (G : Graph n m) (x : Vec n) (k j b : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  data : stored G x s
  cache : dense.ready G s
  limit : s.regs 23 = .inl k
  index : s.regs 22 = .inl j
  bit : s.regs 21 = .inl b

def move : Block :=
  .seq (.op (.copy 4 15)) <| .seq (copy 12) (.op (.alu .wordAdd 22 ![22,1]))

theorem move_spec {b : ℕ} (h : Live G x k j b s)
    (head : Bounds s n) (ptr : s.regs 15 = .inl (COO.width m))
    (src : s.regs 12 = .inl (p+1)) (val : Holds s (p+1) y)
    (sep : LapMatrix.stop n m ≤ p) (fit : p+1+n < 2^w) (index : j+1 < 2^w) :
    ∃ t, Exec w move s t (7*n+5) ∧ Live G y k (j+1) b t := by
  unfold LapMatrix.stop at sep
  have set := exec_copy (dst := 4) ptr (by omega : COO.width m < 2^w)
  let d := s.set 4 (.inl (COO.width m))
  obtain ⟨e,r,_,out,keep,rest⟩ := copy_spec (s := d) (src := 12) (p := COO.width m)
    (q := p+1) (z := fun i => .inr (y i)) ⟨head.one,head.len⟩ rfl src (by decide)
    (by omega : n < 2^w) (by omega) fit.le (by omega) val (fun _ => rfl)
  have inc := exec_wordAdd (dst := 22) ((keep 22 (by decide)).trans h.index)
    ((keep 1 (by decide)).trans head.one) index
  rw [show 7*n+5 = 1+(1+(n*7+2)+1) by omega]
  refine ⟨_,set.seq (r.seq inc),⟨(keep 0 (by decide)).trans h.zero,
    replace_rhs h.data (fun a ha => rest a ha) out,
    dense.stable h.cache (fun i hi _ => rest _ (.inr hi)),
    (keep 23 (by decide)).trans h.limit,rfl,(keep 21 (by decide)).trans h.bit⟩⟩

def body : Block := .seq Direct.call <| .seq flowSetup <| .seq products <| .seq check move

def cost (n : ℕ) := 14*n^2+29*n+69

theorem body_spec (h : Live G x k j 0 s) (space : dense.extent n m < 2^w)
    (index : j+1 < 2^w) :
    let y := P G *ᵥ x
    ∃ t, ExecWithin w body s t (cost n) ∧
      ((Good G y ∧ Live G y 0 (j+1) 1 t) ∨ (¬ Good G y ∧ Live G y k (j+1) 0 t)) := by
  let y := P G *ᵥ x
  let b := Direct.ret n m
  have room : mass b n m < 2^w := by
    change mass b n m+1+n*n < 2^w at space
    omega
  have sep : LapMatrix.stop n m ≤ b := Nat.le_add_right _ _
  obtain ⟨d,run,z,input,inv,voltage⟩ := Direct.call_spec h.zero h.data h.cache space
  obtain ⟨e,setup,tab,regs,rest⟩ := flowSetup_spec z input voltage sep room
  have low : ∀ i < b, e.mem i = d.mem i :=
    fun i hi => rest _ (by unfold flow; omega)
  have stored' : stored G x e := keepSlice input (by
    intro i hi; rw [LapMatrix.length] at hi; change i < LapMatrix.stop n m at hi
    exact low _ (by omega))
  have inv' : dense.ready G e :=
    dense.stable inv (fun i _ hi => low i hi)
  obtain ⟨f,prods,len,double,cross⟩ := products_spec regs tab.data
    (unpack stored').2.2.2 sep room
  have pre : ExecWithin w (.seq Direct.call (.seq flowSetup products)) s f
      (Direct.callCost n m+(17+(18*n+13))) := run.within.seq (setup.within.seq prods)
  have same (i : Reg) (ok : (Cslib.Program.Code.seq Direct.call
      (.seq flowSetup products)).ops.all (fun o => decide (Frame.destination o ≠ some i))) :=
    Frame.reg_of_untouched pre i (fun o ho => of_decide_eq_true (List.all_eq_true.mp ok o ho))
  obtain ⟨g,test,done⟩ := check_spec (by omega : 1 < 2^w) ((same 21 (by decide)).trans h.bit)
    ((same 23 (by decide)).trans h.limit) double cross (solve G x)
  have frame := (Frame.scratch prods {2,3,4,5,7,8,9,10,11} (by decide)).union
    (Frame.scratch test {8,21,23} (by decide))
  have go {l a : ℕ} (endAt : g.regs 23 = .inl l) (bit : g.regs 21 = .inl a) :
      ∃ t, ExecWithin w body s t (cost n) ∧ Live G y l (j+1) a t := by
    have live : Live G x l j a g :=
      ⟨(frame.reg 0 (by decide)).trans ((Elimination.keeps setup 0 (by decide)).trans z),
       keepSlice stored' (fun _ _ => frame.mem _ (by simp)),
       dense.stable inv' (fun _ _ _ => frame.mem _ (by simp)),endAt,
       (Frame.scratch test {8,21,23} (by decide) |>.reg 22 (by decide)).trans
         ((same 22 (by decide)).trans h.index),bit⟩
    obtain ⟨t,mv,out⟩ := move_spec (y := y) live
      ⟨(frame.reg 1 (by decide)).trans regs.one,
        ((Frame.scratch test {8,21,23} (by decide)).reg 2 (by decide)).trans len⟩
      ((frame.reg 15 (by decide)).trans regs.rhs) ((frame.reg 12 (by decide)).trans regs.volt)
      (fun i => (frame.mem _ (by simp)).trans (tab.data i)) sep
      (by unfold mass flow at room; omega) index
    exact ⟨_,(run.within.seq (setup.within.seq (prods.seq (test.seq mv.within)))).mono
      (by unfold cost Direct.callCost Elimination.queryTime; omega),out⟩
  rcases done with ⟨hit,bit,limit⟩|⟨miss,bit,limit⟩
  · obtain ⟨t,exec,out⟩ := go limit bit
    exact ⟨_,exec,.inl ⟨hit,out⟩⟩
  · obtain ⟨t,exec,out⟩ := go limit bit
    exact ⟨_,exec,.inr ⟨miss,out⟩⟩

end
end GraphAlgorithms.Electrical.Power

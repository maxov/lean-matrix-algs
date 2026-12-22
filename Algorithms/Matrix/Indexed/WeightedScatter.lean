import Algorithms.Matrix.Indexed.GatherScatter

/-! Weighted scatter into an initially unknown buffer. The only
inputs are a vector of increments, the keys and the output length. -/
namespace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Updates where
  m : ℕ
  n : ℕ
  index : Fin m → Fin n
  values : Vec m

def updatesEnc : ValueEncoding real Updates :=
  (encProd vectorEnc (encProd indexEnc encWord)).comap
    (fun a => (List.ofFn a.values,indices a.index,a.n)) (by
      rintro ⟨m,n,f,v⟩ ⟨k,l,g,x⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨a,b,rfl⟩ := h
      have hm : m = k := by simpa using congrArg List.length a
      subst k
      have eq : f = g := funext fun i => Fin.ext (congrFun (List.ofFn_injective b) i)
      rw [eq,List.ofFn_injective a])

instance : RealEncodable Updates := ⟨updatesEnc⟩

variable (a : Updates) {w : ℕ} {s : D}

def result := List.ofFn (scattered a.index a.values 0)
def dest := a.m+1+(a.m+1)+1

def weighted : Block :=
  .seq scatterSetup <| .seq (.op (.load 14 5)) <| .seq (.op (.copy 13 4))
    (zeroScatter (.seq (loadAt 9 10 7 3) (loadAt 8 10 6 3)))

theorem weighted_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (updatesEnc.encode a)) (room : dest a+a.n < 2^w) :
    ∃ t, Exec w weighted s t (4*a.n+11*a.m+17) ∧
      slice 5 vectorEnc w (result a) t ∧ Outside s t (dest a) a.n := by
  obtain ⟨left,right⟩ := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn a.values))
    (r := indexEnc.encode (indices a.index) ++ [.inl a.n]) stored
  rw [vector_length,zero_add] at right
  obtain ⟨keys,head⟩ := MatrixAlgorithms.split right
  rw [index_length,outputsSlice_cons] at head
  obtain ⟨len,values⟩ := vector_slice.mp left
  have ids := (index_slice.mp keys).2
  unfold dest at room
  have addr : dest a = a.m+1+(a.m+1)+1 := rfl
  obtain ⟨d,setup,h,base,v,k,ret,mem⟩ := scatterSetup_spec zero len
    (by omega : a.m+1+(a.m+1)+1 < 2^w)
  have load := exec_read (dst := 14) ret ((congrFun mem _).trans head.1)
    (by omega : a.m+1+(a.m+1) < 2^w) (decide_eq_true (show a.n < 2^w by omega))
  have move := exec_copy (s := d.set 14 (.inl a.n)) (dst := 13) (a := 4)
    (n := dest a) base (by unfold dest; omega : dest a < 2^w)
  let e := (d.set 14 (.inl a.n)).set 13 (.inl (dest a))
  have pass := zeroScatter_spec (s := e) (element := .seq (loadAt 9 10 7 3) (loadAt 8 10 6 3))
    (result := scattered a.index a.values 0) (b := a.m*11) rfl rfl h.one room
  obtain ⟨t,run,_,out,_,frame⟩ := pass (by
    intro f regs rest zeros
    exact scatterAdd_spec (index := a.index) (v := a.values) (p := dest a) (q := 1) (r := a.m+2)
      ⟨(regs 1 (by decide)).trans h.one,(regs 2 (by decide)).trans h.len⟩
      ((regs 4 (by decide)).trans base) ((regs 6 (by decide)).trans v) ((regs 7 (by decide)).trans k)
      (by omega) room.le (by omega) (by omega) (.inl (by unfold dest; omega))
      (.inl (by unfold dest; omega)) zeros
      (fun i => (rest _ (by omega)).trans ((congrFun mem _).trans (values i)))
      (fun i => (rest _ (by omega)).trans ((congrFun mem _).trans (ids i))))
  have rest : Outside s t (dest a) a.n := fun j hj =>
    (frame.mem j (by unfold dest at hj; simp; omega)).trans (congrFun mem _)
  refine ⟨_,?_,vector_result ((frame.reg 5 (by decide)).trans ret) (by omega)
    ((rest _ (by unfold dest; omega)).trans head.1) out,rest⟩
  rw [show 4*a.n+11*a.m+17 = 8+(1+(1+(4*a.n+a.m*11+7))) by omega]
  exact setup.seq (load.seq (move.seq run))

theorem weighted_time : Realizes weighted
    (fun w a s => entry updatesEnc w a s ∧ dest a+a.n < 2^w)
    (slice 5 vectorEnc) result (fun a => 4*a.n+11*a.m+17)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (updatesEnc.encode a) ∧ Outside s t (dest a) a.n) := by
  rintro w a _ ⟨⟨_,_,rfl⟩,room⟩
  obtain ⟨t,run,out,rest⟩ := weighted_spec a rfl (initial_slice _) room
  exact ⟨_,run.within,out,a,initial_slice _,rest⟩

theorem weighted_work : RealComputableInO result (· + 1) (fun a => a.n+a.m) := by
  apply weighted_time.work (k := 8) (c := 18) (by decide) (by decide) (by decide) _ (fun a => by omega)
  intro a w hw fit
  obtain ⟨wide,enough⟩ := space_of_width hw
  exact ⟨⟨wide,fit,rfl⟩,by unfold dest; omega⟩

end
end MatrixAlgorithms.Indexed

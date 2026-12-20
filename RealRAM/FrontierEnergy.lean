import RealRAM.Frontier
import RealRAM.CutEval

/-! A single Frontier program computes xᵀLx directly on the edge list. The
encoding stores the endpoints, weights and vector, never products or L. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RealRAM (Graph Vec)
noncomputable section

structure EnergyInput where
  n : ℕ
  m : ℕ
  graph : Graph n m
  x : Vec n

namespace EnergyInput
abbrev Edge := ℕ × ℕ × ℝ
def edges (a : EnergyInput) : List Edge :=
  List.ofFn fun i => ((a.graph.src i).val,(a.graph.dst i).val,a.graph.weight i)

abbrev triple : ValueEncoding real Edge := encProd encWord (encProd encWord encReal)
abbrev raw := encProd (encList triple) (encList encReal)

def pack (a : EnergyInput) := (a.edges,List.ofFn a.x)

theorem injective : Function.Injective pack := by
  rintro ⟨n,m,⟨u,v,w,h⟩,x⟩ ⟨p,q,⟨u',v',w',h'⟩,x'⟩ e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have en : n = p := by simpa using congrArg List.length r
  have em : m = q := by simpa [edges] using congrArg List.length l
  subst p; subst q
  have he := List.ofFn_injective l
  have eu : u = u' := funext fun i => Fin.ext (congrArg Prod.fst (congrFun he i))
  have ev : v = v' := funext fun i => Fin.ext (congrArg (fun e : Edge => e.2.1) (congrFun he i))
  have ew : w = w' := funext fun i => congrArg (fun e : Edge => e.2.2) (congrFun he i)
  have ex : x = x' := List.ofFn_injective r
  subst u'; subst v'; subst w'; subst x'; rfl

instance : RealEncodable EnergyInput := ⟨raw.comap pack injective⟩

def cells (a : EnergyInput) := raw.encode a.pack

theorem extent (a : EnergyInput) : ((encList triple).encode a.edges).length = a.m*3+1 := by
  simpa [ValueEncoding.size,edges] using
    encList_size_of_fixedLength triple (n := 3) (fun _ => rfl) a.edges

theorem size (a : EnergyInput) : a.cells.length = a.m*3+1+(a.n+1) := by
  have h : ((encList encReal).encode (List.ofFn a.x)).length = a.n+1 := by
    simpa [ValueEncoding.size] using
      encList_size_of_fixedLength encReal (n := 1) (fun _ => rfl) (List.ofFn a.x)
  rw [cells,raw,encProd_encode,List.length_append]
  exact congrArg₂ Nat.add a.extent h

theorem field (a : EnergyInput) (i : Fin a.m) (j : ℕ) (hj : j < 3) :
    a.cells[i.val*3+j+1]? =
      (triple.encode ((a.graph.src i).val,(a.graph.dst i).val,a.graph.weight i))[j]? := by
  rw [cells,raw,encProd_encode,List.getElem?_append_left]
  · have hi : i.val < a.edges.length := by simp [edges]
    change ((encList triple).encode a.edges)[_]? = _
    rw [encList_getElem?_of_fixedLength triple (n := 3) (fun _ => rfl) a.edges hi hj]
    simp [edges]
  · change _ < ((encList triple).encode a.edges).length
    rw [extent]; omega

theorem vertex (a : EnergyInput) (i : Fin a.n) :
    a.cells[a.m*3+2+i.val]? = some (.inr (a.x i)) := by
  change (((encList triple).encode a.edges) ++ (encList encReal).encode (List.ofFn a.x))[_]? = _
  rw [List.getElem?_append_right (by rw [extent]; omega),extent,
    show a.m*3+2+i.val-(a.m*3+1) = i.val*1+0+1 by omega]
  have hi : i.val < (List.ofFn a.x).length := by simp
  rw [encList_getElem?_of_fixedLength encReal (n := 1) (fun _ => rfl) _ hi (by decide : 0 < 1)]
  simp [encField_encode]

def term (a : EnergyInput) (i : ℕ) : ℝ :=
  if h : i < a.m then
    let e : Fin a.m := ⟨i,h⟩
    a.graph.weight e * (a.x (a.graph.src e) - a.x (a.graph.dst e))^2
  else 0

def partialEnergy (a : EnergyInput) (i : ℕ) := ∑ j ∈ Finset.range i, a.term j

theorem complete (a : EnergyInput) : a.partialEnergy a.m = a.graph.energy a.x := by
  rw [Graph.energy_eq,partialEnergy,← Fin.sum_univ_eq_sum_range]
  simp [term]

end EnergyInput

namespace Energy
open Scan
/-- Cursor 5 traverses the three cells of an edge. Register 6 points at
the first vertex value after the second length header. -/
def setup : Block :=
  .seq (.op (.load 1 0)) <|
  .seq (.op (.const 3 (.word 1))) <|
  .seq (.op (.const 4 (.rational 0))) <|
  .seq (.op (.const 5 (.word 1))) <|
  .seq (.op (.const 6 (.word 3))) <|
  .seq (.op (.alu .wordMul 6 ![1,6])) <|
  .seq (.op (.alu .wordAdd 6 ![6,3])) (.op (.alu .wordAdd 6 ![6,3]))

def readVertex (r : Fin 12) : Block :=
  .seq (.op (.load r 5)) (.seq (loadAt r 10 6 r) (.op (.alu .wordAdd 5 ![5,3])))

def body : Block :=
  .seq (readVertex 7) <| .seq (readVertex 8) <|
  .seq (.op (.load 9 5)) <|
  .seq (.op (.alu .sub 7 ![7,8])) <|
  .seq (.op (.alu .mul 7 ![7,7])) <|
  .seq (.op (.alu .mul 7 ![9,7])) <|
  .seq (.op (.alu .add 4 ![4,7])) <|
  .seq (.op (.alu .wordAdd 5 ![5,3])) (.op (.alu .wordAdd 2 ![2,3]))

structure Inv (a : EnergyInput) (i : ℕ) (d : D) extends Header a.m i d where
  mem : d.mem = (initial a.cells).mem
  acc : d.regs 4 = .inr (a.partialEnergy i)
  cursor : d.regs 5 = .inl (i*3+1)
  base : d.regs 6 = .inl (a.m*3+2)

variable {w : ℕ} {a : EnergyInput}

private theorem tick {o : Op real 12} {s : D} (r : Fin 12) (v : ℕ ⊕ ℝ)
    (h : o.eval w s = some (s.set r v)) :
    Exec (M := real) w (.op o) s (s.set r v) 1 := Cslib.Program.Exec.op h

private theorem thenDo {c b : Block} {s y t : D} {k : ℕ} (n : ℕ)
    (h : Exec w c s y k) (g : Exec w b y t n) : Exec w (.seq c b) s t (k+n) := h.seq g

set_option maxHeartbeats 800000 in
theorem start (len : a.m*3+2 < 2^w) (wide : 3 < 2^w) :
    ∃ d, Exec w setup (initial a.cells) d 8 ∧ Inv a 0 d := by
  have head : (initial a.cells).mem 0 = .inl a.m := by
    apply cell
    simp [EnergyInput.cells,EnergyInput.raw,EnergyInput.pack,EnergyInput.edges]
  have hm : a.m < 2^w := by omega
  have h1 : 1 < 2^w := by omega
  have mul : a.m*3 < 2^w := by omega
  have add : a.m*3+1 < 2^w := by omega
  unfold setup
  refine ⟨_,thenDo 7 (tick 1 (.inl a.m) ?_) <|
    thenDo 6 (tick 3 (.inl 1) ?_) <|
    thenDo 5 (tick 4 (.inr 0) ?_) <|
    thenDo 4 (tick 5 (.inl 1) ?_) <|
    thenDo 3 (tick 6 (.inl 3) ?_) <|
    thenDo 2 (tick 6 (.inl (a.m*3)) ?_) <|
    thenDo 1 (tick 6 (.inl (a.m*3+1)) ?_) (tick 6 (.inl (a.m*3+2)) ?_), ?_⟩
  · have hz : (initial a.cells).regs 0 = .inl 0 := rfl
    simp [Op.eval,real,model,address,hz,head,Data.move,admissible,hm]
  all_goals first
    | solve | simp! [Op.eval,real,model,constant,Data.put,admissible,Data.set,
        Function.update,evalOp,Fin.forall_fin_two,hm,h1,wide,mul,add,len]
    | refine ⟨⟨Nat.zero_le _,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,rfl⟩
      simp [Data.set,Function.update,EnergyInput.partialEnergy]

theorem vertexRead {d : D} {p b t : ℕ} {z : ℝ}
    (r : Fin 12) (hr : r = 7 ∨ r = 8)
    (h5 : d.regs 5 = .inl p) (h6 : d.regs 6 = .inl b) (h3 : d.regs 3 = .inl 1)
    (src : d.mem p = .inl t) (val : d.mem (b+t) = .inr z)
    (hp : p+1 < 2^w) (ht : b+t < 2^w) :
    Exec w (readVertex r) d
      ((((d.set r (.inl t)).set 10 (.inl (b+t))).set r (.inr z)).set 5 (.inl (p+1))) 4 := by
  have hp' : p < 2^w := by omega
  have ht' : t < 2^w := by omega
  have h6' : (d.set r (.inl t)).regs 6 = .inl b := by
    rcases hr with rfl|rfl <;> simp! [Data.set,Function.update,h6]
  have hr' : (d.set r (.inl t)).regs r = .inl t := by simp [Data.set]
  have read := exec_loadAt (tmp := 10) (dst := r) h6' hr' ht
    (by change admissible w (d.mem (b+t)) = true; rw [val]; rfl)
  change Exec _ _ _ (((d.set r _).set _ _).set r (d.mem (b+t))) _ at read
  rw [val] at read
  refine thenDo 3 (tick r (.inl t) ?_) (thenDo 1 read (exec_wordAdd (a := 5) (b := 3) ?_ ?_ hp))
  · simp [Op.eval,real,model,address,h5,hp',Data.move,src,admissible,ht']
  all_goals rcases hr with rfl|rfl <;> simp! [Data.set,Function.update,h5,h3]

set_option maxHeartbeats 1600000 in
theorem next (fit : a.cells.length ≤ 2^w) (i : ℕ) (d : D) (h : Inv a i d) (hi : i < a.m) :
    ∃ e, Exec w body d e 15 ∧ Inv a (i+1) e := by
  let j : Fin a.m := ⟨i,hi⟩
  let u := a.graph.src j
  let v := a.graph.dst j
  let z := a.graph.weight j
  let q := a.x u - a.x v
  rw [a.size] at fit
  have hv (k : Fin a.n) : d.mem (a.m*3+2+k.val) = .inr (a.x k) :=
    by rw [h.mem]; exact cell (a.vertex k)
  have x0 : d.mem (i*3+1) = .inl u.val := by rw [h.mem]; exact cell (a.field j 0 (by decide))
  have x1 : d.mem (i*3+1+1) = .inl v.val := by rw [h.mem]; exact cell (a.field j 1 (by decide))
  have x2 : d.mem (i*3+1+1+1) = .inr z := by rw [h.mem]; exact cell (a.field j 2 (by decide))
  have first := vertexRead 7 (.inl rfl) h.cursor h.base h.one x0 (hv u)
    (by omega : i*3+1+1 < 2^w) (by omega)
  have second := vertexRead (d := ((((d.set 7 (.inl u.val)).set 10
    (.inl (a.m*3+2+u.val))).set 7 (.inr (a.x u))).set 5 (.inl (i*3+1+1))))
    8 (.inr rfl) rfl (by exact h.base) (by exact h.one)
    x1 (hv v) (by omega : i*3+1+1+1 < 2^w) (by omega)
  have inc : i*3+1+1+1+1 < 2^w := by omega
  have hk : i+1 < 2^w := by omega
  have hz : (i*3+1+1+1) < 2^w := by omega
  have nxt : a.partialEnergy (i+1) = a.partialEnergy i + z * (q*q) := by
    simp [EnergyInput.partialEnergy, Finset.sum_range_succ, EnergyInput.term, hi,
      pow_two,q,z,u,v,j]
  rw [h.mem] at x2
  unfold body
  refine ⟨_,thenDo 11 first <| thenDo 7 second <|
    thenDo 6 (tick 9 (.inr z) ?_) <| thenDo 5 (tick 7 (.inr q) ?_) <|
    thenDo 4 (tick 7 (.inr (q*q)) ?_) <| thenDo 3 (tick 7 (.inr (z*(q*q))) ?_) <|
    thenDo 2 (tick 4 (.inr (a.partialEnergy i + z*(q*q))) ?_) <|
    thenDo 1 (exec_wordAdd (dst := 5) (a := 5) (b := 3) ?_ ?_ inc)
      (exec_wordAdd (dst := 2) (a := 2) (b := 3) ?_ ?_ hk), ?_⟩
  all_goals try refine ⟨⟨hi,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simp! [Op.eval,real,model,Data.set,Function.update,Data.put,Data.move,
    evalOp,address,admissible,Fin.forall_fin_two,h.acc,h.idx,h.one,h.zero,h.len,h.base,
    h.mem,x2,hz,nxt,q,show (i+1)*3+1 = i*3+1+1+1+1 by omega]

end Energy

def energy (a : EnergyInput) := a.graph.energy a.x

/-- The same flat program works for all graph dimensions and fitting widths. -/
def energyProgram := (Scan.program Energy.setup Energy.body).program 0

theorem energy_time (a : EnergyInput) (w : ℕ) (wide : 6 ≤ w) (hi : InputFits w a.cells) :
    ∃ t, ExecutesSlice (M := real) w energyProgram (.initList (.inl 0) a.cells)
      (encReal.encode (energy a)) t ∧ t ≤ 17*a.m+12 := by
  have room : (2:ℕ)^6 ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have fit := hi.1
  rw [a.size] at fit
  have len : a.m*3+2 < 2^w := by
    by_cases h : a.m = 0
    · omega
    · have := (a.graph.src ⟨0,Nat.pos_of_ne_zero h⟩).isLt
      omega
  have pc : (Scan.program Energy.setup Energy.body).size < 2^w :=
    lt_of_lt_of_le (by decide : (Scan.program Energy.setup Energy.body).size < 2^6) room
  obtain ⟨t,ht,le⟩ := Scan.run (l := a.cells) (z := energy a) pc (by omega : a.m < 2^w)
    (Energy.Inv a) (fun _ _ h => h.toHeader) (Energy.start (a := a) len (by omega))
    (Energy.next (a := a) hi.1) (fun _ h => by rw [h.acc,a.complete]; rfl)
  exact ⟨t,ht,by omega⟩

/-- Only the edge list is scanned. The whole input must fit in memory,
including when the graph has isolated vertices and no edges. -/
theorem energy_work : RealComputableInO energy (· + 1) EnergyInput.m := by
  apply UniformComputableInOLogWord.of_program (k := 6) (c := 17) energyProgram
    (by decide) (by decide)
  intro a w hw hi
  obtain ⟨t,ht,le⟩ := energy_time a w (by unfold Cslib.WordRAM.logWidth at hw; omega) hi
  exact ⟨t,ht,by omega⟩

namespace Cut
open RealRAM.Cut
def input (a : Instance) : EnergyInput := ⟨a.n,a.m,a.graph,indicator a.side⟩

theorem injective : Function.Injective input := by
  rintro ⟨n,m,G,S,h⟩ ⟨n',m',G',S',h'⟩ e
  simp only [input,EnergyInput.mk.injEq] at e
  obtain ⟨rfl,rfl,g,v⟩ := e
  cases eq_of_heq g
  have he := eq_of_heq v
  have hs : S = S' := by
    ext i
    have h := congrFun he i
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp_all [indicator]
  subst S'; rfl

instance : RealEncodable Instance := ⟨(EnergyInput.raw.comap EnergyInput.pack
  EnergyInput.injective).comap input injective⟩

/-- The caller supplies the membership vector. Switching the specification
uses an equality proof and leaves the executable and its bound unchanged. -/
theorem capacity_work : RealComputableInO (fun a : Instance => capacity a.graph a.side)
    (· + 1) Instance.m := by
  apply UniformComputableInOLogWord.of_program (k := 6) (c := 17) energyProgram
    (by decide) (by decide)
  intro a w hw hi
  obtain ⟨t,ht,le⟩ := energy_time (input a) w (by unfold Cslib.WordRAM.logWidth at hw; omega) hi
  rw [← energy_eq_capacity]
  change t ≤ 17*a.m+12 at le
  exact ⟨t,ht,by omega⟩

end Cut
end
end MatrixAlgorithms

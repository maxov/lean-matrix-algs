import GraphAlgorithms.Scan
import GraphAlgorithms.Cut

/-! A single Frontier program computes xᵀLx directly on the edge list. The
encoding stores the endpoints, weights and vector, never products or L. -/
namespace GraphAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open MatrixAlgorithms (Vec)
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
open Scan RAMLib.Algebraic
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
  mem : OutputsSlice d.mem 0 a.cells
  acc : d.regs 4 = .inr (a.partialEnergy i)
  cursor : d.regs 5 = .inl (i*3+1)
  base : d.regs 6 = .inl (a.m*3+2)

variable {w : ℕ} {a : EnergyInput}

private theorem thenDo {c b : Block} {s y t : D} {k : ℕ} (n : ℕ)
    (h : Exec w c s y k) (g : Exec w b y t n) : Exec w (.seq c b) s t (k+n) := h.seq g

theorem start {s : D} (hz : s.regs 0 = .inl 0) (idx : s.regs 2 = .inl 0)
    (stored : OutputsSlice s.mem 0 a.cells)
    (len : a.m*3+2 < 2^w) (wide : 3 < 2^w) :
    ∃ d, Exec w setup s d 8 ∧ Inv a 0 d := by
  have head : s.mem 0 = .inl a.m := by
    apply cell stored
    simp [EnergyInput.cells,EnergyInput.raw,EnergyInput.pack,EnergyInput.edges]
  have hm : a.m < 2^w := by omega
  have h1 : 1 < 2^w := by omega
  have mul : a.m*3 < 2^w := by omega
  have add : a.m*3+1 < 2^w := by omega
  unfold setup
  refine ⟨_, thenDo 7 (exec_read hz head (Nat.two_pow_pos _) (decide_eq_true hm)) <|
    thenDo 6 (exec_word h1) <| thenDo 5 exec_zero <| thenDo 4 (exec_word h1) <|
    thenDo 3 (exec_word wide) <| thenDo 2 (exec_wordMul ?_ ?_ hm wide mul) <|
    thenDo 1 (exec_wordAdd ?_ ?_ add) (exec_wordAdd (v := 1) ?_ ?_ len), ?_⟩
  all_goals first
    | rfl
    | exact ⟨⟨Nat.zero_le _, hz, rfl, idx, rfl⟩, stored,
        by simp [Data.set, Function.update, EnergyInput.partialEnergy], rfl, rfl⟩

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
  have read := exec_loadFieldAt (tmp := 10) (dst := r) h6' hr' ht val
  refine thenDo 3 (exec_read h5 src hp' (decide_eq_true ht'))
    (thenDo 1 read (exec_wordAdd (a := 5) (b := 3) ?_ ?_ hp))
  all_goals rcases hr with rfl|rfl <;> simp! [Data.set,Function.update,h5,h3]

theorem next (fit : a.cells.length ≤ 2^w) (i : ℕ) (d : D) (h : Inv a i d) (hi : i < a.m) :
    ∃ e, Exec w body d e 15 ∧ Inv a (i+1) e := by
  let j : Fin a.m := ⟨i,hi⟩
  let u := a.graph.src j
  let v := a.graph.dst j
  let z := a.graph.weight j
  let q := a.x u - a.x v
  rw [a.size] at fit
  have hv (k : Fin a.n) : d.mem (a.m*3+2+k.val) = .inr (a.x k) :=
    cell h.mem (a.vertex k)
  have x0 : d.mem (i*3+1) = .inl u.val := cell h.mem (a.field j 0 (by decide))
  have x1 : d.mem (i*3+1+1) = .inl v.val := cell h.mem (a.field j 1 (by decide))
  have x2 : d.mem (i*3+1+1+1) = .inr z := cell h.mem (a.field j 2 (by decide))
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
  unfold body
  refine ⟨_, thenDo 11 first <| thenDo 7 second <|
    thenDo 6 (exec_read ?_ ?_ hz (v := .inr z) rfl) <|
    thenDo 5 (exec_sub (x := a.x u) (y := a.x v) ?_ ?_) <|
    thenDo 4 (exec_mul (x := q) (y := q) ?_ ?_) <|
    thenDo 3 (exec_mul (x := z) (y := q*q) ?_ ?_) <|
    thenDo 2 (exec_add (x := a.partialEnergy i) (y := z*(q*q)) ?_ ?_) <|
    thenDo 1 (exec_wordAdd ?_ ?_ inc) (exec_wordAdd ?_ ?_ hk), ?_⟩
  all_goals first
    | rfl
    | exact x2
    | exact h.acc
    | exact h.one
    | exact h.idx
    | refine ⟨⟨hi, h.zero, h.len, rfl, h.one⟩, h.mem, ?_, ?_, h.base⟩
  · rw [nxt]
    rfl
  · rw [show (i+1)*3+1 = i*3+1+1+1+1 by omega]
    rfl

open RAMLib

/-- Pointers computed during setup must fit as well as the encoded input. -/
def entry : Rep real 12 EnergyInput := fun w a s =>
  6 ≤ w ∧ InputFits w a.cells ∧ s.regs 0 = .inl 0 ∧ s.regs 2 = .inl 0 ∧ OutputsSlice s.mem 0 a.cells

theorem entry_init (a : EnergyInput) {w : ℕ} (wide : 6 ≤ w) (fit : InputFits w a.cells) :
    entry w a (initial a.cells) :=
  ⟨wide, fit, rfl, rfl, State.outputsSlice_initList (M := real) (r := 12) (.inl 0) _ rfl⟩

/-- The setup establishes the loop invariant without writing memory. -/
def ready : Rep real 12 EnergyInput := fun w a s =>
  a.cells.length ≤ 2^w ∧ Inv a 0 s

theorem setup_spec : Realizes setup entry ready id (fun _ => 8) (Frame Set.univ ∅) := by
  rintro w a s ⟨wide, hi, hz, idx, stored⟩
  have room : (2:ℕ)^6 ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have fit := hi.1
  rw [a.size] at fit
  have len : a.m*3+2 < 2^w := by
    by_cases h : a.m = 0
    · omega
    · have := (a.graph.src ⟨0,Nat.pos_of_ne_zero h⟩).isLt
      omega
  obtain ⟨s, run, inv⟩ := start (a := a) hz idx stored len (by omega)
  exact ⟨s, run.within, ⟨hi.1, inv⟩, Frame.of_no_store run.within (by simp [setup])⟩

theorem loop_done : Realizes (.loop test body) ready (fun _ a t => Inv a a.m t)
    id (fun a => a.m * 17 + 2) (Frame Set.univ ∅) := by
  rintro w a s ⟨fit, hs⟩
  have len : a.m < 2^w := by rw [a.size] at fit; omega
  obtain ⟨t, run, inv⟩ := scan (body := body) (b := 15) 2 1 len (Inv a)
    (fun _ _ h => ⟨h.idx, h.len⟩) hs (by
      intro i d hd hi
      obtain ⟨e, he, h⟩ := next fit i d hd hi
      exact ⟨e, he.within, h⟩)
  exact ⟨t, run, inv, Frame.of_no_store run (by simp [body, readVertex, loadAt])⟩

theorem loop_spec : Realizes (.loop test body) ready (scalarRegs 0 4)
    (fun a => a.graph.energy a.x) (fun a => a.m * 17 + 2) (Frame Set.univ ∅) := by
  apply loop_done.view
  intro _ a _ d _ h _
  change Inv a a.m d at h
  exact ⟨h.zero, by rw [h.acc, a.complete]⟩

end Energy

def energy (a : EnergyInput) := a.graph.energy a.x

/-- A subroutine for callers with live data beyond the input. Register 11 is
the output pointer. Initialize both zero registers explicitly on every call. -/
def energyAt : Scan.Block :=
  .seq (.seq (.op (.const 0 (.word 0))) (.op (.const 2 (.word 0)))) <|
    .seq (.seq Energy.setup (.loop Scan.test Energy.body)) (.op (.store 11 4))

open RAMLib in
theorem energyAt_spec (a : EnergyInput) {w out : ℕ} {s : Scan.D} (wide : 6 ≤ w)
    (fit : InputFits w a.cells) (stored : OutputsSlice s.mem 0 a.cells)
    (ptr : s.regs 11 = .inl out) (room : out < 2^w) :
    ∃ t, ExecWithin w energyAt s t (17*a.m + 13) ∧ Frame (M := real) Set.univ {out} s t ∧
      t.mem out = .inr (energy a) ∧ t.regs 11 = .inl out := by
  have init := (RAMLib.Algebraic.exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)).seq
    (RAMLib.Algebraic.exec_word (dst := 2) (Nat.two_pow_pos w))
  have read := Energy.setup_spec.compFrame Energy.loop_spec
  obtain ⟨d, run, ⟨_, val⟩, frame⟩ := read w a ((s.set 0 (.inl 0)).set 2 (.inl 0))
    ⟨wide, fit, rfl, rfl, stored⟩
  have output : d.regs 11 = .inl out := (Frame.reg_of_untouched run 11 (by
    simp [Energy.setup, Energy.body, Energy.readVertex, loadAt, Frame.destination])).trans ptr
  have save := Exec.store (x := d) (addr := 11) (src := 4) (a := out) (k := w)
    (by simp [real, model, address, output, room])
    (by simp [real, model, admissible, val])
  refine ⟨d.write out (d.regs 4), (init.within.seq (run.seq save.within)).mono ?_,
    ⟨by simp, ?_⟩, by simp [Data.write, val, energy], output⟩
  · simp only [id]; omega
  · intro i hi
    exact (Function.update_of_ne hi _ _).trans (frame.mem i (by simp))

/-- The same flat program works for all graph dimensions and fitting widths. -/
def energyProgram := (Scan.program Energy.setup Energy.body).program 0

/-- Only cell zero can change. The last halt belongs to the assembled program. -/
theorem energy_spec : RAMLib.Realizes (Scan.program Energy.setup Energy.body) Energy.entry
    (RAMLib.Algebraic.slice 0 encReal) energy (fun a => 17*a.m+11)
    (RAMLib.Frame Set.univ {0}) := by
  have h := Energy.setup_spec.compFrame
    (Energy.loop_spec.compFrame (RAMLib.Algebraic.storeScalar 0 4))
  simp only [Set.union_empty, Set.union_self, Set.empty_union, Function.comp_id, id] at h
  exact h.mono (fun a => by omega)

theorem energy_time (a : EnergyInput) (w : ℕ) (wide : 6 ≤ w) (hi : InputFits w a.cells) :
    ∃ t, ExecutesSlice (M := real) w energyProgram (.initList (.inl 0) a.cells)
      (encReal.encode (energy a)) t ∧ t ≤ 17*a.m+12 := by
  have pc : (Scan.program Energy.setup Energy.body).size < 2^w :=
    lt_of_lt_of_le (by decide : (Scan.program Energy.setup Energy.body).size < 2^6)
      (Nat.pow_le_pow_right (by decide) wide)
  exact energy_spec.executesSlice (a := a) (s := Scan.initial a.cells) (Energy.entry_init a wide hi) pc

/-- Only the edge list is scanned. The whole input must fit in memory,
including when the graph has isolated vertices and no edges. -/
theorem energy_work : RealComputableInO energy (· + 1) EnergyInput.m := by
  apply energy_spec.work (k := 6) (c := 17) (by decide) (by decide) (by decide)
  · exact fun a _ hw => Energy.entry_init a ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)
  · intro a; omega

namespace Cut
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
  refine RAMLib.Algebraic.view energy_work input (fun _ => rfl) ?_
  intro a
  rw [← energy_eq_capacity]
  rfl

end Cut
end
end GraphAlgorithms

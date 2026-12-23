import Algorithms.Laplacian.Variants.Grid.Input
import Algorithms.Laplacian.Variants.Grid.Loop
import Algorithms.Laplacian.Variants.Tickets.Radix.Connected

namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
open MatrixAlgorithms.SparseFactor
open Laplacian (problem prepTime)
open Radix (layout)
open Refinement (cache)

variable {w n m r d R B p k : ℕ} {s : D} {a : Refinement.Problem}

def buildFrom (prefixCode : Block) : Block :=
  .seq prefixCode (.seq Radix.initializeRows (.seq loop Radix.pack))

def builder : Block := buildFrom prepare

def extra (n d : ℕ) := 46+(13+(43+13*(n+1)+46*d))+4*n

def widthSize (n m r p k : ℕ) := scale n m r p + Discrete.alphabet n m r k
def Wide (n m r p k w : ℕ) := Cslib.WordRAM.logWidth 12 (widthSize n m r p k) ≤ w

theorem width_limits (hw : Wide n m r p k w) :
    Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ w ∧
    Cslib.WordRAM.logWidth 8 (volume n m r) ≤ w ∧
    Discrete.alphabet n m r k < 2^w ∧ Discrete.alphabet n m r k*((m+n)*r) < 2^w := by
  let u := widthSize n m r p k
  have le : volume n m r ≤ scale n m r p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have high : Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right _ _)))).trans hw
  have low : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ w :=
    (Nat.mul_le_mul (by decide : 8 ≤ 12) (Nat.succ_le_succ (Nat.log_mono_right le))).trans high
  have h : Cslib.WordRAM.logWidth 8 u ≤ w := (Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)).trans hw
  have hi := Elimination.square_space h
  change 64*(u+1)^2 ≤ 2^w at hi
  rw [show (u+1)^2 = u*u+2*u+1 by ring] at hi
  have size : Discrete.alphabet n m r k ≤ u := Nat.le_add_left _ _
  have sml : (m+n)*r ≤ u := by
    have : (m+n)*r ≤ (n+1)*((m+n)*r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    unfold volume at le
    unfold u widthSize
    omega
  have := Nat.mul_le_mul size sml
  exact ⟨high,low,by omega,by omega⟩

variable (G : Graph n m) (b : Vec n) (p : ℕ)

def base (r : ℕ) := (layout (problem G b p) r).pool

def Supplied (r k : ℕ) (t : Words.State) :=
  let q := base G b p r
  let l := Discrete.count n m r k
  let B := Discrete.bits n m r k
  Words.Written q l B (Words.start q l B) t

def initial (r k : ℕ) (t : Words.State) :=
  start G b p r (Discrete.alphabet n m r k) (Discrete.limit n m r k) t

def symbols (r k : ℕ) (t : Words.State) : ℕ → Fin (Discrete.alphabet n m r k) :=
  Random.stream (Words.words (base G b p r) (Discrete.count n m r k) (Discrete.bits n m r k) t)

theorem buffer_fits (hw : Wide n m r p k w) :
    Cslib.WordRAM.Fits w (base G b p r+Discrete.count n m r k) := by
  have fit := (Radix.space (problem G b p) r (width_limits hw).2.1).2.2.1
  have h := room (problem G b p) (d := Discrete.limit n m r k) fit (min_le_left _ _)
  change base G b p r+(n+1)+1+2*Discrete.limit n m r k < 2^w at h
  change base G b p r+(n+1+2*Discrete.limit n m r k) < 2^w
  omega

/-- Both a singular problem and a loaded shifted problem use the same
streaming elimination loop once their respective prefixes have run. -/
theorem buildFrom_spec {shift : Vec n} (nn : ∀ i, 0 ≤ shift i)
    (hr : 0 < r) (hw : Wide n m r p k w)
    (ω : ℕ → Fin (Discrete.alphabet n m r k)) {prefixCode : Block} {start s : D}
    (pre : ExecWithin w prefixCode start s
      (prepTime n+(46+(13+(43+13*(n+1)+46*Discrete.limit n m r k)))))
    (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (Refinement.enc.encode ⟨⟨⟨n,m,G,shift⟩,b⟩,p⟩))
    (num : s.mem (cache ⟨⟨⟨n,m,G,shift⟩,b⟩,p⟩) = .inl r)
    (tape : Source (layout ⟨⟨⟨n,m,G,shift⟩,b⟩,p⟩ r) ω (Discrete.limit n m r k) 0 s)
    (budget : (Discrete.path ω Fin.succ (Elim.setupNonneg G shift nn r hr)).1.draws ≤
      Discrete.limit n m r k) :
    let y := Discrete.path ω Fin.succ (Elim.setupNonneg G shift nn r hr)
    let a : Refinement.Problem := ⟨⟨⟨n,m,G,shift⟩,b⟩,p⟩
    ∃ t, ∃ F : Raw n n,
      ExecWithin w (buildFrom prefixCode) start t
        (Radix.allowance n m r + extra n (Discrete.limit n m r k) + 274*y.1.draws + 7*y.2 - 1) ∧
      Represents y.1 F ∧ slice 7 resultEnc w ⟨n,F⟩ t ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (Refinement.packed a F) ∧ t.regs 0 = .inl 0 ∧
      F.ops.length ≤ (n+1)*((m+n)*r) := by
  let a : Refinement.Problem := ⟨⟨⟨n,m,G,shift⟩,b⟩,p⟩
  let x := layout a r
  let y := Discrete.path ω Fin.succ (Elim.setupNonneg G shift nn r hr)
  let d := Discrete.limit n m r k
  let A := Schur.grounded G shift nn
  let L := Elim.split A r hr
  have cap : L.length ≤ (m+n)*r := split_size A r hr
  obtain ⟨wide,old,fit,square⟩ := Radix.space a r (width_limits hw).2.1
  obtain ⟨v,init,h,mem⟩ := Radix.initialize_with (a := a)
    (source := Source x ω d 0) nn hr zero data num
    (fun _ f => tape.keep f) wide old fit
  obtain ⟨g,j,run,head,out,sz,mg,pay⟩ := loop_spec h square (le_refl n) cap fit budget
  obtain ⟨t,F,pack,rep,stored,ret,z,rest⟩ := Radix.pack_spec (a := a) (r := r) head out sz fit
  refine ⟨_,F,(pre.seq (init.seq (run.seq pack))).mono ?_,rep,result_slice ret stored ?_,
    keepSlice data ?_,stored,z,rep.length.trans sz⟩
  · have ph : potential L (Elim.active n) ≤ 2*L.length := handshake L _
    change j+credit (Elim.initial L) ≤ 19*potential L (Elim.active n)+loopTime n y.1 y.2 at pay
    change prepTime n+(46+(13+(43+13*(n+1)+46*d))) +
      (initTime n m r+11 + (j+(21*y.1.draws+7*n+57))) ≤
      Radix.allowance n m r + extra n d + 274*y.1.draws + 7*y.2 - 1
    unfold Radix.allowance Radix.fixed extra
    unfold loopTime credit at pay
    rw [mul_add n (Pool.Machine.fee n) 104] at pay
    rw [mul_add n (Pool.Machine.fee n) 100]
    omega
  · have len : F.ops.length ≤ (a.n+1)*((a.m+a.n)*r) := rep.length.trans sz
    have dim : a.n = n := rfl
    have off : x.tickets = Radix.place a r+1+1 := rfl
    have eq := x.layout
    change x.high < 2^w at fit
    unfold Radix.place at off
    omega
  intro i hi
  rw [Refinement.size] at hi
  have eq := x.layout
  have off : first x = cache a+1+1 := (address a r).1
  have space : second x+(a.n+1)*((a.m+a.n)*r) = x.tickets := (address a r).2
  have col : first x+(a.n+1)*((a.m+a.n)*r) = second x := rfl
  rw [zero_add]
  change i < cache a at hi
  have fi : i < first x := by omega
  have pi : i < x.pool := by omega
  exact (rest i hi).trans ((mg i fi).trans (mem i pi))

theorem builder_spec {u : Words.State} (hr : 0 < r) (hw : Wide n m r p k w)
    (written : Supplied G b p r k u)
    (budget : (Discrete.run G hr (symbols G b p r k u)).1.draws ≤ Discrete.limit n m r k) :
    let y := Discrete.run G hr (symbols G b p r k u)
    let a := problem G b p
    ∃ t, ∃ F : Raw n n,
      ExecWithin w builder (initial G b p r k u) t
        (Radix.allowance n m r + extra n (Discrete.limit n m r k) + 274*y.1.draws + 7*y.2 - 1) ∧
      Represents y.1 F ∧ slice 7 resultEnc w ⟨n,F⟩ t ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (Refinement.packed a F) ∧ t.regs 0 = .inl 0 ∧
      F.ops.length ≤ (n+1)*((m+n)*r) := by
  obtain ⟨_,low,large,mul⟩ := width_limits hw
  obtain ⟨wide,old,fit,_⟩ := Radix.space (problem G b p) r low
  obtain ⟨s,pre,zero,data,num,tape⟩ := prepare_spec G b p
    (B := Discrete.bits n m r k) (d := Discrete.limit n m r k) (t := u) written
    wide old fit (min_le_left _ _) large mul
  exact buildFrom_spec G b p (shift := 0) (fun _ => le_rfl) hr hw
    (symbols G b p r k u) pre.within zero data num tape budget

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

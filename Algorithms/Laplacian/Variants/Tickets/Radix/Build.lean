import Algorithms.Laplacian.Variants.Tickets.Radix.Loop
import Algorithms.Laplacian.Factor.Storage.Cost

/-! The word arrays precede the pivot and remainder arrays. Adjust the
ordinary workspace addresses before writing any rows. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Radix
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic MatrixAlgorithms.SparseFactor
noncomputable section
open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

def place (a : Problem) (r : ℕ) := cache a + (a.n+1)*((a.m+a.n)*r) + (a.n+1)*((a.m+a.n)*r)
def layout (a : Problem) (r : ℕ) : Arena (a.n+1) ((a.m+a.n)*r) := ⟨place a r+1+1⟩

theorem space (a : Problem) (r : ℕ)
    (hw : Cslib.WordRAM.logWidth 8 (volume a.n a.m r) ≤ w) :
    r < 2^w ∧ (arena a r).high < 2^w ∧ (layout a r).high < 2^w ∧
      ((a.m+a.n)*r)*((a.m+a.n)*r) < 2^w := by
  let u := volume a.n a.m r
  let M := (a.m+a.n)*r
  let B := (a.n+1)*M
  have low : M ≤ B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have size : u = B+a.n+a.m+r+1 := rfl
  have sq : (a.n+1)*B ≤ u*u := Nat.mul_le_mul (by omega) (by omega)
  have sq' : M*M ≤ u*u := Nat.mul_le_mul (by omega) (by omega)
  have hi := Elimination.square_space hw
  change 64*(u+1)^2 ≤ 2^w at hi
  rw [show (u+1)^2 = u*u+2*u+1 by ring] at hi
  have off : (layout a r).tickets = 3*a.m+2*a.n+8+B+B := by
    simp only [layout,place,B,M,cache,number,LapMatrix.start,LapMatrix.rhs,Bool.false_eq_true,
      ↓reduceIte,LapMatrix.stop,COO.width,COO.height,COO.weights,COO.columns]
    omega
  have addr : (layout a r).high = (layout a r).tickets+(a.n+1)+B+B+(a.n+1)+(a.n+1)+(a.n+1)+
      (a.n+1)*B+(a.n+1)*B+M+M+1+B+B+B+(a.n+1)+4*M+3 := rfl
  obtain ⟨wide,fit⟩ := width a r hw
  exact ⟨wide,fit,by omega,by change M*M < _; omega⟩

def shift : Block :=
  .seq (.op (.alu .wordSub 4 ![4,23])) (.seq (.op (.alu .wordSub 4 ![4,23])) reserve)

def beginRows : Block := .seq Machine.start shift

theorem begin_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (wide : r < 2^w)
    (old : (arena a r).high < 2^w) (fit : (layout a r).high < 2^w) :
    let x := layout a r
    ∃ t, Exec w beginRows s t 46 ∧ Header x t ∧
      GroundData a.G a.x r ((a.n+1)*((a.m+a.n)*r)) x.rows t ∧
      t.regs 4 = .inl x.flags ∧ t.mem = s.mem := by
  let x := layout a r
  let y := arena a r
  obtain ⟨d,run,h,g,ptr,mem⟩ := start_spec zero data count wide old
  have ex := x.layout
  have ey := y.layout
  change x.high < 2^w at fit
  have off : x.tickets+(a.n+1)+(a.n+1) = y.flags := by
    unfold x layout place y Arena.flags Arena.pool Arena.v Arena.u arena
    dsimp
    omega
  rw [← off] at ptr
  have pos : x.tickets+(a.n+1)+(a.n+1) < 2^w := by omega
  have one := back (r := 4) ptr h.dim pos
  let u := d.set 4 (.inl (x.tickets+(a.n+1)))
  have two := back (s := u) (r := 4) (a := 4) (i := x.tickets) (j := a.n+1) (b := 23)
    rfl h.dim (by omega : x.tickets+(a.n+1) < 2^w)
  obtain ⟨t,work,head,last⟩ := reserve_spec (s := u.set 4 (.inl x.tickets)) rfl
    h.zero h.one h.dim h.size fit
  have move : Exec w shift d t 11 := one.seq (two.seq work)
  have f := Frame.scratch move.within {j | j = 4 ∨ j = 8 ∨ j = 11 ∨ 20 ≤ j.val} (by decide)
  refine ⟨_,run.seq move,head,⟨head.toPointers,
    (f.reg 2 (by decide)).trans g.len,(f.reg 7 (by decide)).trans g.rows,
    (f.reg 5 (by decide)).trans g.cols,(f.reg 6 (by decide)).trans g.values,
    (f.reg 14 (by decide)).trans g.edges,(f.reg 15 (by decide)).trans g.shift,
    (f.reg 16 (by decide)).trans g.copies,(f.reg 17 (by decide)).trans g.scale,
    (f.reg 18 (by decide)).trans g.zero,?_,?_,?_⟩,last,f.mem_eq.trans mem⟩
  · exact ⟨fun i => (congrFun f.mem_eq _).trans (g.data.1 i),
      fun i => (congrFun f.mem_eq _).trans (g.data.2 i),
      fun i => (congrFun f.mem_eq _).trans (g.data.3 i)⟩
  · exact fun i => (congrFun f.mem_eq _).trans (g.diag i)
  have le : COO.width a.m+a.n ≤ y.rows := g.space
  change COO.width a.m+a.n ≤ x.rows
  omega

def initializeRows : Block := .seq beginRows <| .seq clear (.seq populate seed)


theorem initialize_with {source : D → Prop} (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r)
    (keepTape : ∀ t : D, (∀ j, j < (layout a r).pool → t.mem j = s.mem j) → source t)
    (wide : r < 2^w) (old : (arena a r).high < 2^w) (fit : (layout a r).high < 2^w) :
    let x := layout a r
    let z := Elim.setupNonneg a.G a.x nn r hr
    ∃ t, ExecWithin w initializeRows s t (initTime a.n a.m r+11) ∧
      StateWith x source (Elim.active a.n) Fin.succ z ∅ z.edges t ∧
      (∀ i, i < x.pool → t.mem i = s.mem i) := by
  let x := layout a r
  have eq := x.layout
  have off : cache a+1+1 ≤ x.tickets := by unfold x layout place; dsimp; omega
  have posn : COO.width a.m+a.n ≤ cache a := by
    unfold cache number LapMatrix.start LapMatrix.rhs LapMatrix.stop
    simp
    omega
  obtain ⟨u,run,header,h,base,mu⟩ := begin_spec zero data count wide old fit
  change x.high < 2^w at fit
  obtain ⟨v,init,hv,flags,empty,kv,mv⟩ :=
    clear_spec (x := x) h (by omega) base fit
  have bound := Nat.le_mul_of_pos_left ((a.m+a.n)*r) (Nat.succ_pos a.n)
  obtain ⟨y,scan,rows,ky,my⟩ := populate_spec hv nn hr empty bound
    (by omega : x.ends < 2^w)
  have hy := header.keep (t := y) (fun j hj =>
    (ky j ((show ∀ j : Reg, HighReg j → Retain j by decide) j hj)).trans (kv j hj))
  have low (i) (hi : i < x.pool) : y.mem i = s.mem i :=
    (my i (.inl (by omega))).trans ((mv i (.inl (by omega))).trans (congrFun mu i))
  have marked : Marked (N := a.n+1) ∅ x.flags y :=
    fun i => (my _ (.inl (by omega))).trans (flags i)
  have size := split_size (Schur.grounded a.G a.x nn) r hr
  obtain ⟨t,more,out,mt⟩ := seed_with (source := source) hy
    (fun t mem => keepTape t (fun i hi => (mem i hi).trans (low i hi))) rows marked size fit
  refine ⟨_,(run.within.seq (init.within.seq (scan.seq more.within))).mono ?_,
    out,fun i hi => (mt i hi).trans (low i hi)⟩
  unfold initTime
  omega

theorem initialize_nonneg_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (tape : Loaded (layout a r) supply s)
    (wide : r < 2^w) (old : (arena a r).high < 2^w) (fit : (layout a r).high < 2^w) :
    let x := layout a r
    let z := Elim.setupNonneg a.G a.x nn r hr
    ∃ t, ExecWithin w initializeRows s t (initTime a.n a.m r+11) ∧
      State x supply (Elim.active a.n) Fin.succ z ∅ z.edges t ∧
      (∀ i, i < x.pool → t.mem i = s.mem i) :=
  initialize_with (source := Loaded (layout a r) supply) nn hr zero data count (fun _ mem => tape.keep mem) wide old fit

/-- The edit-value and pivot pointers differ by one full array length.
Use that difference twice to recover the original cache address. -/
def relocate : Block :=
  .seq (.op (.alu .wordSub 11 ![21,20])) <|
  .seq (.op (.alu .wordSub 4 ![4,11])) <|
  .seq (.op (.alu .wordSub 4 ![4,11])) (.op (.copy 7 4))

private theorem relocate_spec {p f B z : ℕ} (h : Send n f B (p+B+B) z s)
    (hp : p+B+B < 2^w) (fit : piv f B < 2^w) :
    ∃ t, Exec w relocate s t 4 ∧ Send n f B p z t ∧ t.mem = s.mem := by
  have diff : piv f B - val f B = B := Nat.add_sub_cancel_left ..
  have sub := exec_wordSub (dst := 11) h.pivot h.weight fit (Nat.le_add_right _ _)
  rw [diff] at sub
  let d := s.set 11 (.inl B)
  have first := back (s := d) (r := 4) (i := p+B) (j := B) (a := 4) (b := 11) h.start rfl hp
  let e := d.set 4 (.inl (p+B))
  have second := back (s := e) (r := 4) (i := p) (j := B) (a := 4) (b := 11) rfl rfl
    (by omega : p+B < 2^w)
  have ret := exec_copy (s := e.set 4 (.inl p)) (dst := 7) (a := 4) (n := p) rfl (by omega : p < 2^w)
  exact ⟨_,sub.seq (first.seq (second.seq ret)),⟨⟨h.one,h.len⟩,h.zero,rfl,rfl,h.row,h.col,
    h.weight,h.pivot,h.dim,h.size⟩,rfl⟩

def pack : Block := .seq Machine.prepare (.seq relocate send)

theorem pack_spec {z : Store (a.n+1)} (h : Header (layout a r) s)
    (stored : Packed ∅ z (layout a r).factor ((a.n+1)*((a.m+a.n)*r)) s)
    (cap : z.draws ≤ (a.n+1)*((a.m+a.n)*r)) (fit : (layout a r).high < 2^w) :
    ∃ t, ∃ F : Raw a.n a.n, ExecWithin w pack s t (21*z.draws+7*a.n+57) ∧
      Represents z F ∧ OutputsSlice t.mem (cache a) (Refinement.packed a F) ∧
      t.regs 7 = .inl (cache a) ∧ t.regs 0 = .inl 0 ∧
      (∀ j, j < cache a → t.mem j = s.mem j) := by
  obtain ⟨u,F,run,ok,ready,mat,diag,mem⟩ := ready_to_send (p := place a r) h rfl stored cap fit
  have eq := (layout a r).layout
  have off : (layout a r).tickets = place a r+1+1 := rfl
  unfold place at ready off
  obtain ⟨v,mv,hv,old⟩ := relocate_spec (w := w) ready (by omega) (by omega)
  obtain ⟨t,work,out,ret,zero,rest,_⟩ := send_spec (w := w) (l := F.ops) (d := F.pivot) hv
    ⟨fun i => (congrFun old _).trans (mat.row i),fun i => (congrFun old _).trans (mat.col i),
      fun i => (congrFun old _).trans (mat.weight i)⟩
    (fun i => (congrFun old _).trans (diag i)) (ok.length.trans cap) (by omega) (by omega)
  have len := ok.length
  exact ⟨_,F,(run.seq (mv.seq work)).within.mono (by omega),ok,out,ret,zero,
    fun j hj => (rest j hj).trans ((congrFun old j).trans (congrFun mem j))⟩

def builder : Block := .seq initializeRows (.seq loop pack)

def fixed (n m r : ℕ) :=
  initTime n m r + 11 + 38*((m+n)*r) + n*(Pool.Machine.fee n+100) + 2 + 7*n + 57

theorem builder_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (tape : Loaded (layout a r) (low supply) s)
    (digits : Digits (layout a r) supply s)
    (hw : Cslib.WordRAM.logWidth 8 (volume a.n a.m r) ≤ w) :
    let z := outcomeNonneg a.G a.x nn hr supply
    let entries := scans supply Fin.succ (Nat.le_succ a.n) (Elim.setupNonneg a.G a.x nn r hr)
      (split_size (Schur.grounded a.G a.x nn) r hr)
    ∃ t, ∃ F : Raw a.n a.n,
      ExecWithin w builder s t (fixed a.n a.m r + 274*z.draws + 7*entries) ∧
      Represents z F ∧ slice 7 resultEnc w ⟨a.n,F⟩ t ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (cache a) (Refinement.packed a F) ∧ t.regs 0 = .inl 0 ∧
      F.ops.length ≤ (a.n+1)*((a.m+a.n)*r) := by
  let x := layout a r
  let A := Schur.grounded a.G a.x nn
  let L := Elim.split A r hr
  have cap : L.length ≤ (a.m+a.n)*r := split_size A r hr
  obtain ⟨wide,old,fit,square⟩ := space a r hw
  obtain ⟨u,init,h,mem⟩ := initialize_nonneg_spec nn hr zero data count tape wide old fit
  obtain ⟨d,b,run,head,out,sz,pre,pay⟩ :=
    loop_spec h (digits.keep mem) square (Nat.le_succ a.n) cap fit
  obtain ⟨t,F,pack,rep,stored,ret,z,rest⟩ := pack_spec head out sz fit
  refine ⟨_,F,(init.seq (run.seq pack)).mono ?_,rep,result_slice ret stored ?_,
    keepSlice data ?_,stored,z,rep.length.trans sz⟩
  · have p : potential L (Elim.active a.n) ≤ 2*L.length := handshake L _
    change b+credit (initial L) ≤ 19*potential L (Elim.active a.n)+
      loopTime a.n (outcomeNonneg a.G a.x nn hr supply)
        (scans supply Fin.succ (Nat.le_succ a.n) (Elim.setupNonneg a.G a.x nn r hr) cap) at pay
    unfold fixed loopTime credit at *
    dsimp only [outcomeNonneg,initial] at *
    omega
  · have len := rep.length.trans sz
    have off : x.tickets = place a r+1+1 := rfl
    have eq := x.layout
    change x.high < 2^w at fit
    unfold place at off
    omega
  intro i hi
  rw [Refinement.size] at hi
  have eq := (layout a r).layout
  have off : (layout a r).tickets = place a r+1+1 := rfl
  unfold place at off
  rw [zero_add]
  exact (rest i (by omega)).trans ((pre i (by omega)).trans (mem i (by omega)))

end
end GraphAlgorithms.Elim.Incidence.Machine.Radix

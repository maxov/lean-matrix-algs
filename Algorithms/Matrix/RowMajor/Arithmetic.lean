import Algorithms.Matrix.RowMajor.Layout

/-! Pointwise operations reuse the input buffer, preserving its dimensions
and length. Either dimension can be zero. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def pairEnc : ValueEncoding real Pair :=
  (encProd tableEnc vectorEnc).comap (fun a => (a.toTable, List.ofFn (flat a.B))) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl, eq⟩ := Prod.mk.inj h
    dsimp only at eq
    rw [flat_injective (List.ofFn_injective eq)])

def scaleEnc : ValueEncoding real Scaled :=
  (encProd tableEnc encReal).comap (fun a => (a.toTable,a.c)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

instance instRealEncodablePair : RealEncodable Pair := ⟨pairEnc⟩
instance instRealEncodableScaled : RealEncodable Scaled := ⟨scaleEnc⟩

def addProgram : Block :=
  .seq tableHeader (.seq (.op (.alu .wordAdd 5 ![5,1])) Kernel.add)

def scaleProgram : Block :=
  .seq tableHeader (.seq (.op (.load 7 5)) Kernel.scale)

def tableFrame (s t : D) := ∀ l, s.mem 2 = .inl l → Outside s t 3 l

private theorem finish {s t : D} {a : Table} {w : ℕ} {B : Mat a.m a.n}
    (h : Stored s 0 a) (hm : a.m < 2^w) (hn : a.n < 2^w)
    (fit : 3+a.m*a.n < 2^w) (zero : t.regs 0 = .inl 0)
    (data : Holds t 3 (flat B)) (frame : Outside s t 3 (a.m*a.n)) :
    slice 0 tableEnc w ⟨a.m,a.n,B⟩ t ∧ tableFrame s t := by
  refine ⟨table_result zero fit.le hm hn
    ⟨(frame 0 (by omega)).trans h.rows,(frame 1 (by omega)).trans h.cols,
      (frame 2 (by omega)).trans h.len,data⟩, ?_⟩
  intro l hl
  exact (Sum.inl.inj (h.len.symm.trans hl)) ▸ frame

theorem add_time : Realizes addProgram (entry pairEnc) (slice 0 tableEnc) sum
    (fun a => 10*(a.m*a.n)+9) tableFrame := by
  rintro w a _ ⟨wide,fit,rfl⟩
  obtain ⟨size,valid⟩ := fit
  let b := vectorEnc.encode (List.ofFn (flat a.B))
  change (tableEnc.encode a.toTable ++ vectorEnc.encode (List.ofFn (flat a.B))).length ≤ 2^w at size
  rw [List.length_append, table_length, vector_length] at size
  have room : 3+a.m*a.n+1 < 2^w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) wide
    omega
  obtain ⟨hm,hn⟩ := dimensions (a := a.toTable) (w := w)
    (fun _ h => valid _ (List.mem_append_left b h))
  obtain ⟨left,right⟩ := MatrixAlgorithms.split (l := tableEnc.encode a.toTable) (r := b)
    (initial_slice (pairEnc.encode a))
  have h := table_slice.mp left
  rw [table_length,zero_add] at right
  obtain ⟨d,start,reg,mem⟩ := header_spec rfl h (by omega : 3+a.m*a.n < 2^w)
  have next := exec_wordAdd (dst := 5) reg.next reg.one room
  let u := d.set 5 (.inl (3+a.m*a.n+1))
  obtain ⟨t,run,_,out,keep,frame⟩ := Kernel.add_spec (s := u) (p := 3) (q := 3+a.m*a.n+1)
    (x := flat a.A) (y := flat a.B) ⟨reg.one,reg.len⟩ reg.first rfl
    (by omega : a.m*a.n < 2^w) (by omega) (by omega) (by omega)
    (fun i => (congrFun mem _).trans (h.data i))
    (fun i => (congrFun mem _).trans ((vector_slice.mp right).2 i))
  exact ⟨t,(start.within.seq (next.within.seq run.within)).mono (by dsimp; omega),
    finish (B := a.A+a.B) h hm hn (by omega) ((keep 0 (by decide)).trans reg.zero) out
      (fun i hi => (frame i hi).trans (congrFun mem i))⟩

theorem scale_time : Realizes scaleProgram (entry scaleEnc) (slice 0 tableEnc) scale
    (fun a => 8*(a.m*a.n)+9) tableFrame := by
  rintro w a _ ⟨_,⟨size,valid⟩,rfl⟩
  change (tableEnc.encode a.toTable ++ encReal.encode a.c).length ≤ 2^w at size
  rw [List.length_append, table_length, encField_encode, List.length_singleton] at size
  obtain ⟨hm,hn⟩ := dimensions (a := a.toTable) (w := w)
    (fun _ h => valid _ (List.mem_append_left (encReal.encode a.c) h))
  obtain ⟨left,right⟩ := MatrixAlgorithms.split (l := tableEnc.encode a.toTable)
    (r := encReal.encode a.c) (initial_slice (scaleEnc.encode a))
  have h := table_slice.mp left
  rw [table_length,zero_add,encField_encode,outputsSlice_cons] at right
  obtain ⟨d,start,reg,mem⟩ := header_spec rfl h (by omega : 3+a.m*a.n < 2^w)
  have read := exec_read (dst := 7) reg.next ((congrFun mem _).trans right.1)
    (by omega : 3+a.m*a.n < 2^w) rfl
  obtain ⟨t,run,_,out,keep,frame⟩ := Kernel.scale_spec (s := d.set 7 (.inr a.c))
    (p := 3) (x := flat a.A) (c := a.c) ⟨reg.one,reg.len⟩ reg.first rfl
    (by omega : a.m*a.n < 2^w) (by omega) (fun i => (congrFun mem _).trans (h.data i))
  exact ⟨t,(start.within.seq (read.within.seq run.within)).mono (by dsimp; omega),
    finish (B := a.c • a.A) h hm hn (by omega) ((keep 0 (by decide)).trans reg.zero) out
      (fun i hi => (frame i hi).trans (congrFun mem i))⟩

theorem add_work : RealComputableInO sum (· + 1) (fun a => a.m*a.n) :=
  add_time.work (k := 8) (c := 10) (by decide) (by decide) (by decide)
    (entry_init pairEnc _) (fun _ => by omega)

theorem scale_work : RealComputableInO scale (· + 1) (fun a => a.m*a.n) :=
  scale_time.work (k := 8) (c := 10) (by decide) (by decide) (by decide)
    (entry_init scaleEnc _) (fun _ => by omega)

end
end MatrixAlgorithms.Dense

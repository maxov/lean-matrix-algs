import MatrixAlgorithms.Rank
import MatrixAlgorithms.Inverse

/-! A rectangular rank test. Form M Mᵀ in scratch, then return the
nonsingularity bit of the checked elimination, even for zero rows. -/
namespace MatrixAlgorithms.Dense
open MatrixAlgorithms.Elimination Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {m d w p q : ℕ} {s t : D} {M : Mat m d}

abbrev gramSpace (m d : ℕ) := d*m+m*m+scratch m+1
abbrev gramBase (q m d : ℕ) := q+d*m

def productSetup : Block :=
  .seq (.op (.copy 6 4)) <| .seq (.op (.alu .wordAdd 4 ![4,2])) <|
  .seq (.op (.copy 12 13)) <| .seq (.op (.copy 13 4)) <| .seq (.op (.copy 17 14)) <|
  .seq (.op (.alu .wordMul 14 ![14,14])) (.op (.alu .wordMul 2 ![14,12]))

def formGram : Block :=
  .seq (update transEntry) <| .seq productSetup (zeroScatter term)

structure GramArgs (m d p q : ℕ) (s : D) : Prop extends Bounds s (d*m) where
  src : s.regs 5 = .inl p
  dest : s.regs 4 = .inl q
  rows : s.regs 14 = .inl m
  cols : s.regs 13 = .inl d

structure GramLayout (w m d p q : ℕ) : Prop where
  sep : p+m*d ≤ q
  cols : d < 2^w
  room : q+gramSpace m d < 2^w
  count : m*m*d < 2^w

structure Gram (M : Mat m d) (q : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  src : s.regs 4 = .inl (gramBase q m d)
  len : s.regs 14 = .inl (m*m)
  dim : s.regs 17 = .inl m
  cur : s.regs 13 = .inl (gramBase q m d+m*m)
  data : Holds s (gramBase q m d) (flat (M * Mᵀ))

def formTime (m d : ℕ) := 11*d*m+4*m^2+20*m^2*d+17

theorem form_spec (sp : GramLayout w m d p q) (h : GramArgs m d p q s)
    (input : Holds s p (flat M)) :
    ∃ t, Exec w formGram s t (formTime m d) ∧ Gram M q t ∧ Outside s t q (d*m+m*m) := by
  obtain ⟨sep,hd,room,count⟩ := sp
  unfold gramSpace scratch at room
  have eq : gramBase q m d = q+d*m := rfl
  have hm : m < 2^w := by omega
  have fit : m*m < 2^w := by omega
  obtain ⟨u,run,_,data,keep,frame⟩ := trans_spec h.toBounds h.rows h.cols h.dest h.src hm hd
    sep (by omega) input
  have init : ∃ v, Exec w productSetup u v 7 ∧ Pointers v p q (gramBase q m d) m d m ∧
      v.regs 13 = .inl (gramBase q m d) ∧ v.regs 14 = .inl (m*m) ∧ v.mem = u.mem := by
    have dst := (keep 4 (by decide)).trans h.dest
    have cols := (keep 13 (by decide)).trans h.cols
    have rows := (keep 14 (by decide)).trans h.rows
    have len := (keep 2 (by decide)).trans h.len
    unfold productSetup
    refine ⟨_,thenDo 6 (exec_copy dst (by omega : q < 2^w)) <|
      thenDo 5 (exec_wordAdd (u := q) (v := d*m) (by exact dst) (by exact len) (by omega)) <|
      thenDo 4 (exec_copy (by exact cols) hd) <|
      thenDo 3 (exec_copy (n := q+d*m) rfl (by omega)) <|
      thenDo 2 (exec_copy (by exact rows) hm) <|
      thenDo 1 (exec_wordMul (i := m) (j := m) (by exact rows) (by exact rows) hm hm fit)
        (exec_wordMul (i := m*m) (j := d) rfl rfl fit hd count),
      ⟨⟨(keep 1 (by decide)).trans h.one,rfl⟩,rfl,(keep 5 (by decide)).trans h.src,rfl,rfl,rfl⟩,
      rfl,rfl,rfl⟩
  obtain ⟨v,start,ptr,cur,len,mem⟩ := init
  obtain ⟨t,mul,_,out,endPtr,rest⟩ := product_spec ptr cur len (A := M) (B := Mᵀ)
    (fun i => (congrFun mem _).trans ((frame _ (by omega)).trans (input i)))
    (fun i => (congrFun mem _).trans (data i)) hm (by omega) (by omega) hd hm (by omega) count
  rw [show formTime m d = 1+(d*m*11+2)+(7+(4*(m*m)+m*m*d*20+7)) by unfold formTime; ring]
  refine ⟨_,run.seq (start.seq mul),⟨(rest.reg 1 (by decide)).trans ptr.one,
    (rest.reg 4 (by decide)).trans ptr.out,(rest.reg 14 (by decide)).trans len,
    (rest.reg 17 (by decide)).trans ptr.cols,endPtr,out⟩,?_⟩
  intro i hi
  exact (rest.mem _ (by simp; omega)).trans ((congrFun mem _).trans (frame _ (by omega)))

def rankSetup : Block :=
  .seq (.op (.copy 5 4)) <| .seq (.op (.copy 6 13)) <|
  .seq (.op (.copy 2 14)) (.op (.copy 14 17))

def rankTest : Block := .seq formGram (.seq rankSetup inverse)

def rankTime (m d : ℕ) := formTime m d+(4+invTime m)

theorem rank_spec (sp : GramLayout w m d p q) (h : GramArgs m d p q s)
    (input : Holds s p (flat M)) :
    ∃ t, Exec w rankTest s t (rankTime m d) ∧ t.regs 7 = .inr (success (M * Mᵀ)) ∧
      t.regs 6 = .inl (gramBase q m d+m*m) ∧ Outside s t q (gramSpace m d) := by
  obtain ⟨u,run,g,frame⟩ := form_spec sp h input
  have room := sp.room
  unfold gramSpace at room
  have eq : gramBase q m d = q+d*m := rfl
  have space : Space w m (gramBase q m d) (gramBase q m d+m*m) := ⟨le_rfl,by omega⟩
  have init : ∃ v, Exec w rankSetup u v 4 ∧
      Input m (gramBase q m d) (gramBase q m d+m*m) v ∧ v.mem = u.mem := by
    unfold rankSetup
    refine ⟨_,thenDo 3 (exec_copy g.src (by omega : gramBase q m d < 2^w)) <|
      thenDo 2 (exec_copy (by exact g.cur) (by omega : gramBase q m d+m*m < 2^w)) <|
      thenDo 1 (exec_copy (by exact g.len) space.fits.2.1) (exec_copy (by exact g.dim) space.fits.1),
      ⟨⟨g.one,rfl⟩,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨v,setup,args,mem⟩ := init
  obtain ⟨t,inv,out,rest⟩ := inverse_spec space args (A := M * Mᵀ)
    (fun i => (congrFun mem _).trans (g.data i))
  refine ⟨_,run.seq (setup.seq inv),out.flag,out.inv,?_⟩
  intro i hi
  unfold gramSpace at hi
  exact (rest _ (by omega)).trans ((congrFun mem _).trans (frame _ (by omega)))

def gramCheck : Block := .seq transSetup (.seq rankTest (.op (.store 6 7)))

/-- Includes the final store and halt. -/
def gramTime (m d : ℕ) := 51+11*d*m+23*m+27*m^2+20*m^2*d+48*m^3

def gramFlag (a : Table) := success (a.A * a.Aᵀ)

theorem gramFlag_eq_one (a : Table) : gramFlag a = 1 ↔ LinearIndependent ℝ a.A.row := by
  rw [← row_gram_iff]
  simp [gramFlag,success]

def gramReady : Rep real 24 Table := fun w a s =>
  s.regs 0 = .inl 0 ∧ Stored s 0 a ∧ GramLayout w a.m a.n 3 (3+a.m*a.n)

theorem gram_spec {a : Table} (h : gramReady w a s) :
    ∃ t, Exec w gramCheck s t (11+rankTime a.m a.n) ∧
      slice 6 encReal w (gramFlag a) t ∧ Outside s t (3+a.m*a.n) (gramSpace a.m a.n) := by
  obtain ⟨zero,input,sp⟩ := h
  have room := sp.room
  unfold gramSpace scratch at room
  obtain ⟨d,setup,head,base,src,cols,rows,_,mem⟩ :=
    transSetup_spec zero input (by omega : a.m < 2^w) sp.cols (by omega)
  obtain ⟨e,run,val,ptr,rest⟩ := rank_spec (M := a.A) sp ⟨head,src,base,rows,cols⟩
    (fun i => (congrFun mem _).trans (input.data i))
  let u := gramBase (3+a.m*a.n) a.m a.n+a.m*a.m
  have fit : u < 2^w := by unfold u gramBase; omega
  have store := Exec.store (x := e) (k := w) (src := 7) (addr := 6) (a := u)
    (by simp [real,model,address,ptr,show gramBase (3+a.m*a.n) a.m a.n+a.m*a.m < 2^w from fit]; rfl)
    (by simp [real,model,admissible,val])
  rw [val] at store
  rw [show 11+rankTime a.m a.n = 10+(rankTime a.m a.n+1) by omega]
  refine ⟨_,setup.seq (run.seq store),⟨u,ptr,fit,?_,?_,?_⟩,?_⟩
  · exact fit
  · simp [OutputsSlice,encReal,Data.write,gramFlag]
  · simp [encReal,admissible]
  · intro i hi
    have ne : i ≠ u := by unfold gramSpace scratch at hi; unfold u gramBase; omega
    exact (Function.update_of_ne ne _ _).trans ((rest _ hi).trans (congrFun mem _))

def gramSize (a : Table) := a.m^3+a.m^2*a.n

theorem gram_time : Realizes gramCheck gramReady (slice 6 encReal) gramFlag
    (fun a => 11+rankTime a.m a.n) (fun s t => ∃ a : Table, Stored s 0 a ∧
      Outside s t (3+a.m*a.n) (gramSpace a.m a.n)) := by
  intro w a s h
  obtain ⟨t,run,out,rest⟩ := gram_spec h
  exact ⟨t,run.within,out,a,h.2.1,rest⟩

theorem gram_price (m d : ℕ) : 11+rankTime m d+1 = gramTime m d := by
  unfold rankTime formTime invTime gramTime
  ring

theorem gram_init {a : Table} (hw : Cslib.WordRAM.logWidth 8 (gramSize a) ≤ w)
    (hd : a.n < 2^w) : gramReady w a (initial (tableEnc.encode a)) := by
  have room := (space_of_width hw).2
  unfold gramSize at room
  have small := cubic_terms a.m
  have extra := Nat.mul_le_mul_right a.n (show a.m ≤ a.m^2 by nlinarith)
  refine ⟨rfl,table_slice.mp (initial_slice _),le_rfl,hd,?_,?_⟩
  · unfold gramSpace scratch
    rw [Nat.mul_comm a.n a.m,← sq]
    omega
  · rw [← sq]
    omega

theorem gramCheck_spec (M : Mat m d) (hw : Cslib.WordRAM.logWidth 8 (m^3+m^2*d) ≤ w)
    (hd : d < 2^w) :
    ExecutesSlice (M := real) w (gramCheck.program 6)
      (.initList (.inl 0) (tableEnc.encode ⟨m,d,M⟩))
      (encReal.encode (success (M * Mᵀ))) (gramTime m d) := by
  obtain ⟨t,run,out,_⟩ := gram_spec (gram_init (a := ⟨m,d,M⟩) hw hd)
  rw [← gram_price]
  exact out.halt run (lt_of_lt_of_le (by decide : gramCheck.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

theorem gram_work :
    UniformComputableInOLogWord tableEnc encReal gramFlag gramSize (· + 1) := by
  apply gram_time.work (k := 8) (c := 98) (by decide) (by decide) (by decide)
  · intro a w hw fit
    exact gram_init hw (dimensions fit.2).2
  · intro a
    rw [gram_price]
    unfold gramTime gramSize
    have small := cubic_terms a.m
    have extra := Nat.mul_le_mul_right a.n (show a.m ≤ a.m^2 by nlinarith)
    rw [mul_assoc 11,Nat.mul_comm a.n a.m,mul_assoc 20]
    omega

end
end MatrixAlgorithms.Dense


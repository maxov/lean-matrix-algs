import Algorithms.Laplacian.Resistance.Fixed
import Computation.RAM.ReadOnly

/-! Read a pair of columns directly in the stored resistance table.
The two arguments are vertex indices in registers. The result is one
field element. The table, its pointer and all other memory survive. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Resident
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r k w : ℕ} {G : Graph n m} {A : Dense.Mat r n}
    {s : D} {u v : Fin n} {ε : ℝ}

private def fetch : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 23)) <|
  .seq (loadAt 12 13 23 1) <| .seq (loadAt 10 13 13 1) <|
  .seq (.op (.alu .wordAdd 13 ![13,1])) (loadAt 16 10 13 10)

def query : Block := .seq fetch queryPair

private theorem fetch_spec (table : slice 23 answerEnc w (answer G A) s) :
    ∃ t p, Exec w fetch s t 9 ∧ Columns n r p t ∧ t.regs 16 = .inr G.unitWeight ∧
      t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15 ∧ t.regs 23 = s.regs 23 ∧
      n < 2^w ∧ r < 2^w ∧ ArrayAt t w p (Dense.flat A) := by
  obtain ⟨p,base,fit,room,vals,ok⟩ := table
  let dim : Dense.Table := ⟨r,n,A⟩
  let unit := Sum.inr (α := ℕ) G.unitWeight
  change p+(Dense.tableEnc.encode dim ++ [unit]).length ≤ 2^w at room
  rw [List.length_append,Dense.table_length,List.length_singleton] at room
  change p+(3+r*n+1) ≤ 2^w at room
  have dims := Dense.dimensions (a := dim) (w := w)
    (fun z hz => ok z (List.mem_append_left [unit] hz))
  obtain ⟨data,tail⟩ := splitCells (l := Dense.tableEnc.encode dim) (t := [unit]) vals
  have arr := Dense.table_slice.mp data
  rw [Dense.table_length,← Nat.add_assoc,outputsSlice_cons] at tail
  have hr : r < 2^w := dims.1
  have hn : n < 2^w := dims.2
  refine ⟨_,p+3,thenDo 8 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 7 (exec_read (a := p) (v := .inl r) (by exact base) arr.rows fit (decide_eq_true hr)) <|
    thenDo 5 (exec_loadWordAt (a := p) (i := 1) (j := n) (by exact base) rfl
      (by omega) hn arr.cols) <|
    thenDo 3 (exec_loadWordAt (a := p+1) (i := 1) (j := r*n) rfl rfl
      (by omega) (by omega) arr.len) <|
    thenDo 2 (exec_wordAdd (u := p+2) (v := 1) rfl rfl (by omega))
      (exec_loadFieldAt (a := p+3) (i := r*n) rfl rfl (by omega) tail.1),
    ⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl,hn,hr,by omega,arr.data⟩

theorem query_spec (table : slice 23 answerEnc w (answer G A) s)
    (left : s.regs 14 = .inl u.val) (right : s.regs 15 = .inl v.val) :
    ∃ t, ExecWithin w query s t (12*r+19) ∧
      t.regs 11 = .inr (estimate A u v / G.unitWeight) ∧ t.regs 23 = s.regs 23 := by
  obtain ⟨d,p,load,col,scale,a,b,ptr,hn,hr,arr⟩ := fetch_spec table
  obtain ⟨t,run,val,keep,_⟩ := queryPair_spec G col (a.trans left) (b.trans right) scale hn hr arr
  exact ⟨t,(load.within.seq run).mono (by omega),val,(keep 23 (by decide)).trans ptr⟩

def bank (le : 32 ≤ k) : Fin 24 ↪ Fin k := Registers.initial (by omega)

def code (le : 32 ≤ k) := Registers.rename (bank le) query

def args (le : 32 ≤ k) (s : Data real k) (u v : Fin n) :=
  (s.set (bank le 14) (.inl u.val)).set (bank le 15) (.inl v.val)

def Ready (le : 32 ≤ k) (h : G.PositiveConnected) (r w : ℕ) (ε : ℝ) (s : Data real k) :=
  128 ≤ r ∧ ∃ A : Dense.Mat r n, slice (bank le 23) answerEnc w (answer G A) s ∧
    (∀ u v, |estimate A u v / G.unitWeight - value h u v| ≤ ε * value h u v)

theorem of_returned {le : 32 ≤ k} {h : G.PositiveConnected} {x : Online.Flat.Exit k}
    (pos : 128 ≤ r) (ok : Request.observe le (returned h r w ε) x) : Ready le h r w ε x.2 := by
  obtain ⟨A,_,src,good⟩ := ok
  obtain ⟨p,ptr,lo,hi,data,valid⟩ := src
  exact ⟨pos,A,⟨p,ptr,lo,hi,data,valid⟩,good⟩

/-- After preprocessing, the caller may reuse every cell outside the
matrix and its scale. The only register that must survive is the pointer. -/
theorem Ready.retain {le : 32 ≤ k} {h : G.PositiveConnected} {a : Data real k}
    (ok : Ready le h r w ε a) :
    ∃ p, a.regs (bank le 23) = .inl p ∧ p+(r*n+4) ≤ 2^w ∧
      ∀ b : Data real k, b.regs (bank le 23) = .inl p →
        (∀ j, p ≤ j → j < p+(r*n+4) → b.mem j = a.mem j) → Ready le h r w ε b := by
  obtain ⟨pos,A,⟨p,ptr,lo,hi,data,valid⟩,good⟩ := ok
  have size : (answerEnc.encode (answer G A)).length = r*n+4 := by
    change (Dense.tableEnc.encode ⟨r,n,A⟩ ++ [Sum.inr (α := ℕ) G.unitWeight]).length = _
    rw [List.length_append,Dense.table_length,List.length_singleton]
    dsimp
    omega
  refine ⟨p,ptr,by rwa [size] at hi,fun b reg keep =>
    ⟨pos,A,⟨p,reg,lo,hi,?_,valid⟩,good⟩⟩
  apply Record.keepSlice data
  rw [size]
  exact keep

/-- A read-only call through halt in the original bank. The same postcondition
permits any subsequent query with no new statistical failure event. -/
theorem run {le : 32 ≤ k} {h : G.PositiveConnected} {a : Data real k}
    (ok : Ready le h r w ε a) (u v : Fin n) :
    let x := args le a u v
    let prog := (code le).program (bank le 11)
    (∀ fuel, Clock.Space w prog fuel ⟨0,x⟩ 0) ∧
    ∃ (y : Data real k) (z : ℝ) (j : ℕ), j+1 ≤ 12*r+20 ∧
      Runs w prog ⟨0,x⟩ ⟨(code le).size,y⟩ j ∧ Executes w prog ⟨0,x⟩ (.inr z) (j+1) ∧
      |z-value h u v| ≤ ε * value h u v ∧ y.mem = a.mem ∧
      y.regs (bank le 23) = a.regs (bank le 23) ∧ Ready le h r w ε y := by
  let x := args le a u v
  let A0 := Registers.view (bank le) x
  obtain ⟨pos,A,⟨p,ptr,lo,hi,data,valid⟩,good⟩ := ok
  have ready : slice 23 answerEnc w (answer G A) A0 := by
    refine ⟨p,?_,lo,hi,data,valid⟩
    change x.regs (bank le 23) = _
    simp [x,args,Data.set,ptr]
  have left : A0.regs 14 = .inl u.val := by
    change x.regs (bank le 14) = _
    simp [x,args,Data.set]
  have right : A0.regs 15 = .inl v.val := by
    change x.regs (bank le 15) = _
    simp [x,args,Data.set]
  obtain ⟨b,exec,result,base⟩ := query_spec ready left right
  obtain ⟨y,⟨j,bound,go⟩,eq,_⟩ := Registers.invokeWithin (x := x) (by omega : 24 ≤ k) exec
  change Registers.view (bank le) y = b at eq
  change Exec w (code le) x y j at go
  subst b
  have hr : r < 2^w := (Dense.dimensions (a := ⟨r,n,A⟩) (w := w)
    (fun z hz => valid z (List.mem_append_left [Sum.inr G.unitWeight] hz))).1
  have pc (i : ℕ) (hi : i ≤ (code le).size) : real.validPC w i = true := by
    have small : query.size < 128 := by decide
    rw [code,Registers.size] at hi
    exact decide_eq_true (by omega : i < 2^w)
  have ret : y.regs (bank le 11) = .inr (estimate A u v / G.unitWeight) := result
  have keep : y.regs (bank le 23) = a.regs (bank le 23) := by
    change y.regs (bank le 23) = x.regs (bank le 23) at base
    simpa [x,args,Data.set] using base
  have stop := go.executes (bank le 11) pc (by rw [ret]; rfl)
  rw [ret] at stop
  have path := go.runs_program (bank le 11) pc
  have ro : readOnly (code le) := by rfl
  have mem : y.mem = a.mem := readOnly.prefix ro path
  refine ⟨readOnly.space ro _ _ _,y,_,j,by omega,path,stop,good u v,mem,keep,pos,A,?_,good⟩
  exact ⟨p,keep.trans ptr,lo,hi,by rw [mem]; exact data,valid⟩

end GraphAlgorithms.Graph.Resistance.Resident

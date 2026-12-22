import Algorithms.Graph.Incidence.Laplacian
import Algorithms.Matrix.Operator.Scalar

/-! Compute (x+y)ᵀL(x+y) from two vectors and the three stored edge
arrays. The input remains live. The two scratch vectors hold the
sum and its Laplacian image, both computed by the program. -/
namespace GraphAlgorithms.EnergySum
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Edges (laplacian)
noncomputable section

structure Input where
  n : ℕ
  m : ℕ
  G : Graph n m
  x : Vec n
  y : Vec n

def request (a : Input) : Request Edges.Network :=
  ⟨a.n,a.n,⟨rfl,a.m,a.G⟩,a.x,a.y⟩

def enc : ValueEncoding real Input :=
  (requestEnc laplacian).comap request (by
    rintro ⟨n,m,G,x,y⟩ ⟨u,v,H,a,b⟩ h
    simp only [request,Request.mk.injEq] at h
    obtain ⟨rfl,_,e,hx,hy⟩ := h
    have eq := eq_of_heq e
    simp only [Edges.Network.mk.injEq] at eq
    obtain ⟨rfl,f⟩ := eq
    rw [eq_of_heq f,eq_of_heq hx,eq_of_heq hy])

instance : RealEncodable Input := ⟨enc⟩

def sum : Block :=
  .seq (point 14 20 23) (update (.seq (pair 1) (.op (.alu .add 8 ![8,9]))))

def program : Block :=
  .seq (Shared.prepare false) <| .seq sum <|
    .seq (invoke laplacian.code 14 18 23 22) (Shared.finishDot 23)

variable (a : Input) {w : ℕ} {s : D}

def limit := (request a).limit laplacian
def energy := a.G.energy (a.x+a.y)

theorem energy_of_sum (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (enc.encode a))
    (room : limit a+2+a.n+a.n < 2^w) :
    ∃ t, ExecWithin w program s t (23*a.n+38*a.m+48) ∧
      slice 19 encReal w (energy a) t ∧ Outside s t (limit a) (2+a.n+a.n) := by
  let z := request a
  have data := z.unpack laplacian stored
  have eq : limit a = z.base+a.G.cells.length := rfl
  have ep : z.base = z.right+a.n+1 := rfl
  have er : z.right = a.n+1+1 := rfl
  obtain ⟨d,start,h,out,tmp,mem⟩ := Shared.prepare_spec laplacian (reuse := false) zero data
    (by change limit a+2+a.n < 2^w; omega : _ < 2^w)
  change d.regs 23 = .inl (limit a+2) at out
  change d.regs 22 = .inl (limit a+2+a.n) at tmp
  obtain ⟨e,move,bounds,r,l,saved,same⟩ := point_spec h.toHeader h.rows h.rhs out
    (by decide) (by decide) (by omega : a.n < 2^w) (by omega) (by omega)
  have plus := binary_one (op := (.op (.alu .add 8 ![8,9]))) (f := (· + ·)) rfl
    (fun _ _ _ _ ha hb => exec_add ha hb)
  obtain ⟨f,add,_,v,_,frame⟩ := zip_spec (x := a.x) (y := a.y) (lhs := 1)
    (q := z.right) (out := limit a+2) plus bounds bounds.one r l (by decide)
    (by omega : limit a+2+a.n ≤ 2^w) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i => (congrFun (same.trans mem) _).trans (data.x i))
    (fun i => (congrFun (same.trans mem) _).trans (data.y i))
  have prep : Exec w sum d f (3+(1+(a.n*10+2))) := move.seq add
  have k := preserves prep.within (by decide)
  have hf : Header f a.n := h.toHeader.keep k
  have cells : OutputsSlice f.mem z.base a.G.cells := keepSlice (l := a.G.cells) data.data
    (fun i hi => (frame _ (by omega)).trans (congrFun (same.trans mem) _))
  obtain ⟨g,lap,_,prod,keep,rest⟩ := Implements.invoke_spec (x := a.x+a.y) (Edges.lap_spec a.G)
    hf hf.rows ((k 18 (by decide)).trans h.matrix) ((k 23 (by decide)).trans out)
    ((k 22 (by decide)).trans tmp) (by decide) (by decide) (by decide)
    (show Space w a.n a.n z.base (limit a+2) (limit a+2+a.n) a.G.cells from
      ⟨by omega,le_rfl,room⟩) cells v
  have live := k.trans keep
  change Outside f g (limit a+2+a.n) a.n at rest
  obtain ⟨t,done,ans,last⟩ := Shared.finishDot_spec (x := a.x+a.y) (y := a.G.lap.mulVec (a.x+a.y))
    (hf.keep keep) (p := limit a) (u := limit a+2) (q := limit a+2+a.n)
    ((live 19 (by decide)).trans h.next) ((live 23 (by decide)).trans out) (by decide)
    ((live 22 (by decide)).trans tmp) (by omega) room (by omega)
    (fun i => (rest _ (by omega)).trans (v i)) prod
  refine ⟨_,(start.within.seq (prep.within.seq (lap.seq done))).mono (by omega),ans,?_⟩
  intro i hi
  exact (last _ (by omega)).trans ((rest _ (by omega)).trans
    ((frame _ (by omega)).trans (congrFun (same.trans mem) _)))

theorem work : RealComputableInO energy (· + 1) (fun a => a.n+a.m) := by
  have spec : Realizes program (fun w a s => entry enc w a s ∧ limit a+2+a.n+a.n < 2^w)
      (slice 19 encReal) energy (fun a => 23*a.n+38*a.m+48)
      (fun s t => ∃ a, OutputsSlice s.mem 0 (enc.encode a) ∧
        Outside s t (limit a) (2+a.n+a.n)) := by
    rintro w a _ ⟨⟨_,_,rfl⟩,room⟩
    obtain ⟨t,run,out,frame⟩ := energy_of_sum a rfl (initial_slice _) room
    exact ⟨_,run,out,a,initial_slice _,frame⟩
  apply spec.work (k := 8) (c := 49) (by decide) (by decide) (by decide) _ (fun _ => by omega)
  intro a w hw fit
  obtain ⟨wide,enough⟩ := space_of_width hw
  have size : limit a = a.n+1+1+a.n+1+a.G.cells.length := rfl
  rw [Graph.cells_length] at size
  exact ⟨⟨wide,fit,rfl⟩,by omega⟩

end
end GraphAlgorithms.EnergySum

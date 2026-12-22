import Algorithms.Solvers.Richardson.Invoke

/-! One preconditioned iteration for arbitrary composed plans. The two calls
reuse all temporary space. The residual replaces the image before the second
call. No caller supplies initial values for the temporary cells. -/
namespace MatrixAlgorithms.Solver
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
open Preconditioned (Input Fixed)
noncomputable section

variable {F G : Shape} (A : Plan F) (B : Plan G) (z : Input F G)
    {w i u l : ℕ} {s t : D}

def buf := Preconditioned.standard A.toStorage B.toStorage true z
def tail := Preconditioned.extent A.toStorage B.toStorage z
def capacity := max (A.temp z.a) (B.temp z.d)
def limit := tail A B z + 1 + z.n + z.n + capacity A B z + max A.depth B.depth

def encoding : ValueEncoding real (Input F G) :=
  (encProd (Preconditioned.enc A.toStorage B.toStorage) encWord).comap
    (fun z => (z,capacity A B z)) (fun _ _ eq => (Prod.mk.inj eq).1)

abbrev Changes : D → D → Prop :=
  Frame Set.univ (Set.Ico 1 (1+z.n) ∪ Set.Ico (tail A B z+1) (limit A B z))

structure Ready (w i : ℕ) (s : D) : Prop extends
    Fixed A.toStorage B.toStorage z (buf A B z) w i s where
  temp : s.mem (tail A B z) = .inl (capacity A B z)
  fit : limit A B z < 2^w

def live (i : ℕ) : Rep real 24 (Vec z.n) := fun w x s =>
  Ready A B z w i s ∧ Holds s 1 x

theorem offsets :
    1+z.n ≤ (buf A B z).rhs ∧ (buf A B z).rhs+z.n < (buf A B z).mat ∧
    (buf A B z).mat+(A.cells z.a).length < (buf A B z).aux ∧
    (buf A B z).aux+(B.cells z.d).length = tail A B z :=
  have h := Preconditioned.offsets A.toStorage B.toStorage true z
  ⟨h.1,h.2.1,h.2.2.1,rfl⟩

variable {A B z}

theorem Ready.keep (h : Ready A B z w i s) (k : Preserves s t) (fr : Changes A B z s t) :
    Ready A B z w i t := by
  have := offsets A B z
  have out : (buf A B z).out = 0 := rfl
  refine ⟨⟨⟨h.toHeader.keep k,(k 15 (by decide)).trans h.rate,(k 16 (by decide)).trans h.count,
    (k 17 (by decide)).trans h.idx,(k 18 (by decide)).trans h.mat,
    (k 19 (by decide)).trans h.precond,(k 20 (by decide)).trans h.rhs,
    (k _ h.saveCur.1).trans h.cur,(k _ h.saveImg.1).trans h.img,(k 22 (by decide)).trans h.res,
    (k 23 (by decide)).trans h.corr⟩,(fr.mem _ ?_).trans h.len,
    fun j => (fr.mem _ ?_).trans (h.right j),keepSlice h.data (fun j hj => fr.mem _ ?_),
    keepSlice h.aux (fun j hj => fr.mem _ ?_),h.room,h.fits,h.sep,h.saveCur,h.saveImg⟩,
    (fr.mem _ ?_).trans h.temp,h.fit⟩ <;> simp only [Set.mem_union,Set.mem_Ico] <;> omega

theorem changes (rest : Outside s t u l)
    (range : (u = 1 ∧ l = z.n) ∨ (tail A B z+1 ≤ u ∧ u+l ≤ limit A B z)) :
    Changes A B z s t := by
  refine ⟨by simp,?_⟩
  intro (j : ℕ) hj
  simp at hj
  exact rest j (by omega)

variable (A B z)

def step (x : Vec z.n) := x + z.rate • B.action z.d (z.b - A.action z.a x)
def price (x : Vec z.n) := A.cost z.a x + B.cost z.d (z.b - A.action z.a x) + 21*z.n + 30
def update : Block :=
  .seq (A.invoke 18 1 21) <| .seq (Preconditioned.difference 21) <|
    .seq (B.invoke 19 22 23) (Preconditioned.updateX 1)

theorem update_spec (i : ℕ) :
    Realizes (update A B) (live A B z i) (live A B z i) (step A B z) (price A B z)
      (Changes A B z) := by
  rintro w x s ⟨h,hx⟩
  have off := offsets A B z
  have space := h.fit
  have layout : limit A B z = tail A B z+1+z.n+z.n+capacity A B z+max A.depth B.depth := rfl
  have cap : capacity A B z = max (A.temp z.a) (B.temp z.d) := rfl
  obtain ⟨d,runA,ax,keepA,restA⟩ := A.invoke_spec (a := z.a) (x := x)
    (r := tail A B z) (u := tail A B z+1) (q := 1) (src := 1) (dst := 21)
    h.toHeader h.mat h.cur h.img (by decide) (by decide) (by decide)
    h.res h.corr h.temp (le_max_left ..)
    (show Space w z.n z.n _ _ _ _ from ⟨by omega,by omega,by omega⟩)
    (by omega : _ ≤ limit A B z) (by omega) space h.data hx
  have frA : Changes A B z s d := changes restA (by omega)
  have hd := h.keep keepA frA
  obtain ⟨e,sub,res,keepD,restD⟩ := Preconditioned.difference_spec hd.toFixed ax
  change Outside d e (tail A B z+1) z.n at restD
  have frD : Changes A B z d e := changes restD (by omega)
  have he := hd.keep keepD frD
  obtain ⟨f,runB,c,keepB,restB⟩ := B.invoke_spec (a := z.d) (x := z.b-A.action z.a x)
    (r := tail A B z) (u := tail A B z+1+z.n) (q := tail A B z+1)
    he.toHeader he.precond he.res he.corr (by decide) (by decide) (by decide)
    he.res he.corr he.temp (le_max_right ..)
    (show Space w z.n z.n _ _ _ _ from ⟨by omega,by omega,by omega⟩)
    (by omega : _ ≤ limit A B z) (by omega) space he.aux res
  have frB : Changes A B z e f := changes restB (by omega)
  have hf := he.keep keepB frB
  have current : Holds f 1 x := fun j =>
    (restB _ (by omega)).trans ((restD _ (by omega)).trans ((restA _ (by omega)).trans (hx j)))
  obtain ⟨t,last,out,k,rest⟩ := Preconditioned.updateX_spec hf.toFixed current c
  have final : Changes A B z f t := changes rest (.inl ⟨rfl,rfl⟩)
  exact ⟨t,(runA.seq (sub.seq (runB.seq last))).mono (by unfold price; omega),
    ⟨hf.keep k final,out⟩,frA.trans (frD.trans (frB.trans final))⟩

end
end MatrixAlgorithms.Solver

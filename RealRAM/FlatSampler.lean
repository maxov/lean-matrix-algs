import RealRAM.FlatRandom

namespace RealRAM.Flat
open Random RandomCode Random.Sample
noncomputable section
variable {w : ℕ} {ext : Bool}

/-- Exact target execution with an external observation horizon. Running
out of this observation budget returns none, as does a fault. -/
def observe (p : Text) : ℕ → ℕ → State w → Option (State w)
  | 0,_,_ => none
  | n+1,i,s =>
    match nextPC p (i,s) with
    | some (j,t) => observe p n j t
    | none => match p[i]? with
      | some .halt => some s
      | _ => none

theorem observe_eq {p : Text} {n : ℕ} {x y : ℕ × State w}
    (h : Steps p x y n) (k : ℕ) :
    observe p (n+k) x.1 x.2 = observe p k y.1 y.2 := by
  induction h generalizing k with
  | refl => rw [zero_add]
  | tail b c n _ step ih =>
    change nextPC p b = some c at step
    rw [Nat.add_assoc,ih,Nat.add_comm 1,observe,Prod.mk.eta,step]

/-- Reject oversized text before fetching any instructions. -/
def drive (p : Text) (fuel pc : ℕ) (s : State w) : Option (State w) :=
  if p.length < 2^w then observe p fuel pc s else none

def binary (p : RandomCode ext) := assemble (random p)
def start (ω : Tape) (i : ℕ) : Reg := {tape := ω,cursor := i}

theorem everyTape (p : RandomCode ext) (s : Memory) (ω : Tape) (i T : ℕ)
    (space : (binary p).length < 2^w)
    (peak : (p.execute s ω i).result.usage.peakNat < 2^w)
    (tm : (p.execute s ω i).result.usage.steps ≤ T) :
    drive (binary p) (3*T+1) 0 (pack w s,start ω i) =
      some (pack w (p.execute s ω i).result.value,start ω (p.execute s ω i).cursor) := by
  obtain ⟨n,b,path,halt⟩ := assembled (random_simulation p s (start ω i) rfl peak)
  change n ≤ 3*(p.execute s ω i).result.usage.steps at b
  rw [drive, ite_eq_left space]
  change observe (assemble (random p)) _ _ _ = _
  rw [show 3*T+1 = n+(3*T-n+1) by omega,observe_eq path,observe]
  simp [nextPC,halt,RandomCode.execute,start,consume]

/-- The same width and horizon suffice for all tapes. The target event
reads the actual finite status word. A timeout or fault counts as failure. -/
def fails (m : Option (State w)) (h : 5 < 2^w) : ℝ :=
  match m with
  | none => 1
  | some (t,_) => if (t.nat (⟨5,h⟩,⟨0,Nat.two_pow_pos _⟩)).val = 1 then 0 else 1

theorem sampler_failure (n k : ℕ) (hn : 0 < n) (s : Memory)
    (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k)
    (space : (binary sampler).length < 2^w) (wide : max k (2*n+5) < 2^w)
    (N : ℕ) (padding : (sampler.law s).depth ≤ N) :
    Tree.uniform N (fun ω => fails
      (drive (binary sampler) (3*cap n k+1) 0 (pack w s,start ω 0)) (by omega)) = reject n ^ k := by
  rw [← failure hn hs hk,mass,← Tree.padded _ N padding]
  congr 1
  funext ω
  obtain ⟨_,_,_,time,peak⟩ := paths hn hs hk ω 0
  rw [everyTape sampler s ω 0 _ space (peak.trans_lt wide) time]
  let r := (sampler.execute s ω 0).result.value
  have bound : r.nat 5 0 ≤ 1 := by
    let u := ((rawSampler.execute s ω 0).result.value)
    have e : r = (run status emptyEnv u).value := by
      unfold r sampler
      rw [seq_eq]; rfl
    rw [e]
    simp only [status,run,setReg,NatExpr.eval,NatExpr.read]
    split <;> simp [Memory.writeNat]
  change (if r.nat 5 0 % 2^w = 1 then (0:ℝ) else 1) =
    if decode r = none then 1 else 0
  rw [Nat.mod_eq_of_lt (by omega),decode]
  split <;> simp

end
end RealRAM.Flat

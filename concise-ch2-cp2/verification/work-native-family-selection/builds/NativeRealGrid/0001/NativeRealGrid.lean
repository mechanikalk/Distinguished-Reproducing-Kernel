import NativeRealKernel

/-! A degree-p power needs p+1 consecutive natural arguments on each
axis to recover every scalar probe equation. A common offset permits
testing only the upper triangle. Only the probes have two-slot support. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeRealGrid
open NativeCompletedScalarAlgebra
open NativeSampling
open NativeRealObstruction (paired)
open NativeRealKernel (Vec Real kernel e e_real dot_probe dot_comm target)
universe u
variable {Ω : Type u}

theorem power_degree {ι : Type u} (p : Nat) (a b c : ι → Scalar) :
    Degree p (fun t i => (a i+t*b i)^p*c i) := by
  induction p with
  | zero => exact fun _ _ => rfl
  | succ p ih =>
    have he := degree_affine p a b (fun _ => 0) ih
    have h (x y : Scalar) : 0+x*(x^p*y)=x^(p+1)*y := by
      rw [Lean.Grind.Semiring.pow_succ]
      grind only
    simp only [h] at he
    exact he

def node (p m : Nat) (i : Fin (p+1)) : Scalar := ((m+i.val : Nat) : Scalar)

theorem node_real (p m : Nat) (i : Fin (p+1)) : star (node p m i)=node p m i :=
  NativeCauchyScalars.star_nat _

theorem node_injective (p m : Nat) (i j : Fin (p+1)) (h : node p m i=node p m j) : i=j := by
  have he := NativeCauchyScalars.embed_injective h
  have hu : m+i.val=m+j.val := Rat.natCast_inj.mp (congrArg NativeGaussianRational.Scalar.re he)
  omega

theorem node_range (p m k : Nat) :
    (∃ i : Fin (p+1), node p m i=(k : Scalar)) ↔ m≤k ∧ k≤m+p := by
  constructor
  · rintro ⟨i,hi⟩
    have he := NativeCauchyScalars.embed_injective hi
    have hu : m+i.val=k := Rat.natCast_inj.mp (congrArg NativeGaussianRational.Scalar.re he)
    omega
  · rintro ⟨hl,hu⟩
    refine ⟨⟨k-m,by omega⟩,?_⟩
    simp only [node,show m+(k-m)=k by omega]

variable (S : Sampling Ω) (p : Nat) (a b : Ω → Scalar)

def Entry (s t : Scalar) : Prop :=
  S.eval (fun x => (a x+s*b x)^p*(a x+t*b x)^p) ((1+s*t)^p)

def slice (t s : Scalar) (i : Option Ω) : Scalar :=
  (paired a 1 i+s*paired b t i)^p * paired (fun x => (a x+t*b x)^p) 1 i

theorem slice_degree (t : Scalar) : Degree p (slice p a b t) :=
  power_degree p _ _ _

theorem valid_iff (s t : Scalar) :
    Valid S (slice p a b t s) ↔ Entry S p a b s t := by
  simp only [Valid,slice,paired,Entry,show ∀ x : Scalar, x*1=x by intro; grind only]

theorem swap {s t : Scalar} (h : Entry S p a b s t) : Entry S p a b t s :=
  S.congr h (fun _ => by grind only) (congrArg (fun z : Scalar => z^p) (by grind only))

theorem extend (m : Nat) (t : Scalar)
    (h : ∀ i : Fin (p+1), Entry S p a b (node p m i) t) (s : Scalar) :
    Entry S p a b s t := by
  apply (valid_iff S p a b s t).mp
  apply interpolate S p m (slice_degree p a b t)
  intro k hl hu
  obtain ⟨i,hi⟩ := (node_range p m k).mpr ⟨hl,hu⟩
  rw [← hi]
  exact (valid_iff S p a b _ t).mpr (h i)

def Grid (m n : Nat) : Prop :=
  ∀ i j : Fin (p+1), Entry S p a b (node p m i) (node p n j)

theorem grid_iff (m n : Nat) : Grid S p a b m n ↔ ∀ s t, Entry S p a b s t := by
  constructor
  · intro h s t
    exact swap S p a b (extend S p a b n s
      (fun j => swap S p a b (extend S p a b m _ (fun i => h i j) s)) t)
  · exact fun h i j => h _ _

theorem no_grid (hp : 2≤p) (m n : Nat) : ¬ Grid S p a b m n :=
  fun h => NativeRealObstruction.no_power S p hp a b
    (fun s t _ _ => (grid_iff S p a b m n).mp h s t)

def Triangle (m : Nat) : Prop :=
  ∀ i j : Fin (p+1), i≤j → Entry S p a b (node p m i) (node p m j)

theorem triangle_iff (m : Nat) : Triangle S p a b m ↔ Grid S p a b m m := by
  constructor
  · intro h i j
    by_cases hij : i≤j
    · exact h i j hij
    · exact swap S p a b (h j i (by omega))
  · exact fun h i j _ => h i j

theorem failing_pair (hp : 2≤p) (m : Nat) :
    ∃ i j : Fin (p+1), i≤j ∧ ¬Entry S p a b (node p m i) (node p m j) := by
  apply Classical.byContradiction
  intro hn
  exact no_grid S p a b hp m m ((triangle_iff S p a b m).mp
    (fun i j hij => Classical.byContradiction fun h => hn ⟨i,j,hij,h⟩))

/-- The bound is sufficient. No minimality of the number of tests is asserted. -/
theorem certificate (hp : 2≤p) (m : Nat) :
    (∀ t, Degree p (slice p a b t)) ∧
    (∀ i j, node p m i=node p m j → i=j) ∧
    (∀ k : Nat, (∃ i, node p m i=(k : Scalar)) ↔ m≤k ∧ k≤m+p) ∧
    (Triangle S p a b m ↔ ∀ s t, Entry S p a b s t) ∧
    ∃ i j : Fin (p+1), i≤j ∧ ¬Entry S p a b (node p m i) (node p m j) :=
  ⟨slice_degree p a b,node_injective p m,node_range p m,
    (triangle_iff S p a b m).trans (grid_iff S p a b m m),failing_pair S p a b hp m⟩

def probe (n p m : Nat) (i : Fin (p+1)) : Vec (n+2) := e n (node p m i)

theorem probe_real (n p m : Nat) (i : Fin (p+1)) : Real (probe n p m i) :=
  e_real n _ (node_real p m i)

/-- The original real power kernel already fails at a pair of these real
probes. No condition on the sample coordinates is needed. -/
theorem kernel_failure {n : Nat} (hp : 2≤p) (m : Nat) (label : Ω → Vec (n+2)) :
    ∃ i j : Fin (p+1), i≤j ∧
      ¬S.eval (fun x => kernel p (probe n p m i) (label x)*kernel p (label x) (probe n p m j))
        (kernel p (probe n p m i) (probe n p m j)) := by
  obtain ⟨i,j,hij,h⟩ := failing_pair S p (fun x => label x 0) (fun x => label x 1) hp m
  refine ⟨i,j,hij,fun he => h (S.congr he ?_ (target n p _ _))⟩
  intro x
  rw [probe,probe,kernel,kernel,dot_probe,dot_comm _ (e n _),dot_probe]

end Concise.NativeRealGrid

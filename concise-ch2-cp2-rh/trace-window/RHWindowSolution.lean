import RHWindowSample

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- Output for every recovered turn. It includes the exact band
    tests, a strict obstruction for all finite paths, and the
    approximation result in the first two overlapping bands. -/
def WindowConclusions (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∃ o, Origin Q o ∧ (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
    let S := Gaussian Q e o i
    (∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
      ∃ b l v g h x y, ro_positive Q e o b ∧ am_mul Q e o b b n ∧
        IntrinsicSum Q b b l ∧ IntrinsicSum Q n e v ∧
        IntrinsicSum Q g l v ∧ IntrinsicSum Q v l h ∧
        IntrinsicSum Q e x b ∧ am_mul Q e o x x g ∧
        IntrinsicSum Q b e y ∧ am_mul Q e o y y h ∧
        ∀ s a d m, IntrinsicSum Q s a e → IntrinsicSum Q a d s → NormAt Q e o d m →
          (PrimeBand Q e o n s ↔ Critical Q e o s ∧ WindowLe Q e o g m ∧ WindowLe Q e o m h) ∧
          (PrimeBand Q e o n s → ∀ c z j t, Casimir Q e o s c → IntrinsicSum Q c e z →
            IntrinsicSum Q n z j → IntrinsicSum Q j e t →
            ∀ u v, IntrinsicSum Q u v t → am_mul Q e o u v n → am_star Q e o u v)) ∧
    (∃ s a c z p n q, IntrinsicSum Q s a e ∧ IntrinsicSum Q a i s ∧
      Critical Q e o s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ IntrinsicSum Q e z o ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ IntrinsicSum Q e e n ∧ NormAt Q e o p n ∧
      am_mul Q e o p p q ∧ PrimeBand Q e o n s ∧ PathTrace Q e o S K L z q o ∧
      TraceApproach Q e o S K L s ∧ TraceDecay Q e o S K L s) ∧
    ∃ α β γ μ, RadiusScale Q e o α β γ μ ∧
      (∀ s a d m, IntrinsicSum Q s a e → IntrinsicSum Q a d s → NormAt Q e o d m →
        (∀ c z r t, Casimir Q e o s c → IntrinsicSum Q c e z →
          PathTrace Q e o S K L z r t → SameRow Q t o → Critical Q e o s ∧ ro_less Q e o γ m)) ∧
    ∃ p q ν b y H, IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧
      NormAt Q e o p μ ∧ IntrinsicSum Q μ i q ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o q ν ∧ (∃ t, IntrinsicSum Q μ μ t ∧ IntrinsicSum Q t e ν) ∧
      ro_positive Q e o b ∧ am_mul Q e o b b ν ∧ IntrinsicSum Q b e y ∧ am_mul Q e o y y H ∧
    ∀ s a d m, IntrinsicSum Q s a e → IntrinsicSum Q a d s → NormAt Q e o d m →
      WindowLe Q e o m H →
      ((PrimeBand Q e o μ s ∨ PrimeBand Q e o ν s) ↔ (Critical Q e o s ∧ WindowLe Q e o γ m)) ∧
      ((∃ r n, PrimeEquation Q e o i r ∧ NormAt Q e o r n ∧ PrimeBand Q e o n s) ↔
        (Critical Q e o s ∧ WindowLe Q e o γ m)) ∧
      ((Critical Q e o s ∧ WindowLe Q e o γ m) → ∀ j, rc_count Q e o j → ∃ k, rc_count Q e o k ∧ rpow_at Q e o μ j k ∧
          (PowerApproximation Q e o S K L p μ k s ∨ PowerApproximation Q e o S K L q ν k s))

theorem window_solution (sol : rax_solution Q e K L) : WindowConclusions Q e K L := by
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,ra_origin w,turn_exists w,?_⟩
  intro i hi S
  have eq : ∀ x, S x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  refine ⟨?_,window_sample w hi eq k' l',?_⟩
  · intro p n hp pn
    obtain ⟨b,l,v,g,h,x,y,pb,bb,dbl,ne,lo,up,ex,xx,by',yy⟩ := window_frame w hi hp pn
    refine ⟨b,l,v,g,h,x,y,pb,bb,dbl,ne,lo,up,ex,xx,by',yy,?_⟩
    intro s a d m sa ad dn
    have iff' := window_iff w (powers_norm w hi hp pn).1 pb bb dbl ne lo up sa ad dn
    refine ⟨iff',?_⟩
    intro band c z j t cs shift nz je
    obtain ⟨line,gm,mh⟩ := iff'.mp band
    exact (window_all w pb bb dbl ne lo up sa ad dn cs shift nz je line gm mh).2
  obtain ⟨α,β,γ,μ,scale⟩ := radius_scale w
  obtain ⟨p,q,ν,b,y,H,ei,hp,pn,mi,hq,qn,five,pb,bb,by',yy,overlap⟩ := window_overlap w hi scale
  refine ⟨α,β,γ,μ,scale,fun _ _ _ _ sa ad dn _ _ _ _ =>
    window_strict w hi eq k' l' scale sa ad dn,p,q,ν,b,y,H,ei,hp,pn,mi,hq,qn,five,pb,bb,by',yy,?_⟩
  intro s a d m sa ad dn up
  obtain ⟨pair,any⟩ := overlap s a d m sa ad dn up
  refine ⟨pair,any,?_⟩
  intro target j cj
  obtain ⟨k,ck,pow,net⟩ := powers_family w hi eq k' l' scale.1 cj
  exact ⟨k,ck,pow,(pair.mpr target).elim (fun u => .inl (net p μ s hp pn u))
    (fun u => .inr (net q ν s hq qn u))⟩

#print axioms WindowConclusions
#print axioms window_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

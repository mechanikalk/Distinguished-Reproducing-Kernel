import RHRadiusInequality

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

/-- The original local return input supplies the unique radius,
    the finite inequality, and both outcomes on the critical line. -/
theorem radius_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        let S := Gaussian Q e o i
        ∃ α β γ μ, RadiusScale Q e o α β γ μ ∧
        (∀ a b c m, RadiusScale Q e o a b c m → SameRow Q β b ∧ SameRow Q α a ∧ SameRow Q γ c) ∧
        (∀ s, Aligned Q e s → ∃ a d n, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
          NormAt Q e o d n ∧
          (∀ c z x t l k h, Casimir Q e o s c → IntrinsicSum Q c e z →
            PathTrace Q e o S K L z x t → NormAt Q e o x l → IntrinsicSum Q e l k →
            NormAt Q e o t h →
            ∃ A B C R, am_mul Q e o k γ A ∧ am_mul Q e o k n B ∧ IntrinsicSum Q B h C ∧
              ro_real_square Q e o R ∧ IntrinsicSum Q A R C) ∧
          (TraceDecay Q e o S K L s → Critical Q e o s ∧ ¬ am_star Q e o s s ∧
            ∃ l, ro_real_square Q e o l ∧ IntrinsicSum Q γ l n)) ∧
        (∃ s, IntrinsicSum Q s s e ∧ am_star Q e o s s ∧ Critical Q e o s ∧
          ¬ TraceDecay Q e o S K L s ∧ ¬ TraceApproach Q e o S K L s) ∧
        ∃ p n s c z, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
          PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
          Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ PathTrace Q e o S K L z p o ∧
          TraceDecay Q e o S K L s ∧ Critical Q e o s ∧ ¬ am_star Q e o s s
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices proved : result from ⟨proved,(hs_member_rule sol _).mp proved⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi S
  have eq : ∀ x, S x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  obtain ⟨α,β,γ,μ,scale⟩ := radius_scale w
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨s,c,z,_,cs,shift,_,_,path,near,rs,nonreal,on⟩ := residual_prime_root w hi eq k' l' hp pn
  refine ⟨α,β,γ,μ,scale,fun _ _ _ _ => radius_unique w scale,?_,
    radius_midpoint w hi eq k' l' scale,
    p,n,s,c,z,ei,two,hp,pn,cs,shift,path,gap_approach w hi eq k' l' rs near,on,nonreal⟩
  intro r rr
  obtain ⟨a,d,j,_,_,ra,ad,dj,_,_,_,_,sq⟩ := gap_parameter w rr
  obtain ⟨m,dn⟩ := scalar_norm w (am_star_axis w dj)
  refine ⟨a,d,m,ra,ad,dn,?_,?_⟩
  · intro b y x t l k h cb by' col nl el tt
    exact radius_inequality w hi eq k' l' scale (sq b y cb by') dn col nl el tt
  · intro decay
    obtain ⟨line,real,lower⟩ := radius_critical w hi eq k' l' scale rr decay
    exact ⟨line,real,lower a d m ra ad dn⟩

/-- Both witnesses inhabit one selected pair. -/
theorem radius_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop)
      (x p s c z : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧
      IntrinsicSum Q x x e ∧ Critical Q e o x ∧
      ¬ TraceDecay Q e o (Gaussian Q e o i) K L x ∧
      ¬ TraceApproach Q e o (Gaussian Q e o i) K L x ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧
      Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ PathTrace Q e o (Gaussian Q e o i) K L z p o ∧
      TraceDecay Q e o (Gaussian Q e o i) K L s ∧ Critical Q e o s ∧ ¬ am_star Q e o s s := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,pair,⟨⟨i,hi⟩,all⟩,_⟩ := (radius_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,_,_,⟨x,xx,_,line,no,nr⟩,p,_,s,c,z,ei,_,hp,_,cs,shift,path,near,on,off⟩ :=
    all i hi
  exact ⟨X,Q,e,o,i,K,L,x,p,s,c,z,ee,zero,pair,hi,xx,line,no,nr,ei,hp,cs,shift,path,near,on,off⟩

#print axioms radius_return
#print axioms radius_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

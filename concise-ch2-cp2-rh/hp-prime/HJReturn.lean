import HJSight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

/-- From the original selection input, the two signed values recover
    the full prime trace zero. All powers have a forced return equation
    and at either signed value exactly the odd powers yield zero. -/
theorem hj_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        (∃ p n, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
          PrimeEquation Q e o i p ∧ NormAt Q e o p n) ∧
        (∀ p, PrimeEquation Q e o i p → ∃ n, NormAt Q e o p n) ∧
        ∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n → ∃ q,
          IntrinsicSum Q e n q ∧ ro_positive Q e o q ∧
          (∀ a, rc_count Q e o a → ∃ x, rpow_at Q e o p a x) ∧
          (∀ d z, am_mul Q e o d d z →
            (∀ t, ProbeTrace Q e o K L i d p t ↔ IntrinsicSum Q q z t) ∧
            (∀ a x, rpow_at Q e o p a x → ¬ SameRow Q a o →
              ∃ t, ProbeTrace Q e o K L i d x t ∧ ∀ r, ProbeTrace Q e o K L i d x r → SameRow Q r t) ∧
            (∀ a x y m t A B C r s, rpow_at Q e o p a x → am_mul Q e o p x y → am_mul Q e o p y m →
              ProbeTrace Q e o K L i d p t → ProbeTrace Q e o K L i d x A →
              ProbeTrace Q e o K L i d y B → am_mul Q e o n A r → am_mul Q e o t B s →
              (ProbeTrace Q e o K L i d m C ↔ IntrinsicSum Q C r s))) ∧
          (∀ h d a, am_mul Q e o i h d → am_mul Q e o h h a →
            (∀ t, ProbeTrace Q e o K L i d p t ↔ IntrinsicSum Q a t q) ∧
            (ProbeTrace Q e o K L i d p o ↔ ∃ U V, HOEigen Q e o K L p h U V)) ∧
          (∀ h d, am_mul Q e o i h d → (∃ U V, HOEigen Q e o K L p h U V) →
            (∀ a x, rpow_at Q e o p a x → (ProbeTrace Q e o K L i d x o ↔
              ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a)) ∧
            (∀ a x, rpow_at Q e o p a x →
              ((∃ T, WeakString Q e o K L i d x T ∧ JoinedMode Q e o T) ↔
               ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a)) ∧
            ∀ u a x, IntrinsicSum Q n u o → rpow_at Q e o p a x →
              ∃ y m r t, am_mul Q e o x x y ∧ am_mul Q e o p y m ∧
                rpow_at Q e o u a r ∧ IntrinsicSum Q r r t ∧ ¬ SameRow Q t o ∧
                ProbeTrace Q e o K L i d y t ∧ ProbeTrace Q e o K L i d m o) ∧
          ∃ h g, IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
            am_mul Q e o h h q ∧ am_mul Q e o g g q ∧
            HJHit Q e o K L i p n h ∧ HJHit Q e o K L i p n g ∧
            ∀ t, (∃ U V, HOEigen Q e o K L p t U V) ↔ SameRow Q t h ∨ SameRow Q t g
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  refine ⟨⟨p,n,ei,two,(prime_iff_atom w hi).mpr atom,pn⟩,?_,?_⟩
  · intro p hp
    obtain ⟨n,norm,_⟩ := gaussian_norm w hi hp.1
    exact ⟨n,norm⟩
  intro p n hp norm
  obtain ⟨r,pr,pn⟩ := id norm
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  refine ⟨q,en,ho_positive w pr pn en,?_,?_,
    fun _ _ _ => hj_compare w k' l' hi hp pr pn en,
    ?_,?_⟩
  · intro a ha
    obtain ⟨x,_,pow,_⟩ := rpow_total w (ad_axis w pn) ha
    exact ⟨x,pow⟩
  · intro d z dd
    exact ⟨fun _ => hj_trace w k' l' hi hp norm dd en,
      fun _ _ => hj_trace_total w k' l' hi hp norm dd,
      fun _ _ _ _ _ _ _ _ _ _ => hj_recur w k' l' hi hp norm dd⟩
  · intro h d ih ev
    have pair := hj_pattern w k' l' hi hp pr pn en ih ev
    exact ⟨pair.1,fun _ _ => hj_sight w k' l' hi hp pr pn en ih ev,pair.2⟩
  obtain ⟨h,g,hg,diff,_,_,hh,gg,only⟩ := ho_roots w k' l' pr pn en
  exact ⟨h,g,hg,diff,hh,gg,hj_hit w k' l' hi hp pr pn en hh,
    hj_hit w k' l' hi hp pr pn en gg,only⟩

/-- The same closed realization supplies the norm-two prime and
    both centered states, each with the two explicit walks. -/
theorem hj_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (i p n q h g : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      Turn Q e o i ∧ IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧ am_mul Q e o h h q ∧ am_mul Q e o g g q ∧
      HJHit Q e o K L i p n h ∧ HJHit Q e o K L i p n g := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hj_return (polar_recover sol ee)).2 e ee
  obtain ⟨⟨p,n,ei,two,hp,pn⟩,_,all⟩ := law i hi
  obtain ⟨q,en,_,_,_,_,_,h,g,hg,diff,hh,gg,left,right,_⟩ := all p n hp pn
  exact ⟨X,Q,e,o,K,L,i,p,n,q,h,g,ee,origin,pair,hi,ei,two,hp,pn,en,hg,diff,hh,gg,left,right⟩

#print axioms hj_return
#print axioms hj_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

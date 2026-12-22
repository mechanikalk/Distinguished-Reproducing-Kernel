import ParticleCovarianceFormula
import ParticleCovarianceChange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}
variable {T' R' U' A' B' C' H' I' J' : X → X → Prop}

/-- The three transported area outputs determine the entire graph
    of the motion. For the converse compare both candidate outputs
    using the very same three readings and cancel the doubling. -/
theorem particle_covariance_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T') (ku : TableAction K U')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (areaT : ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (pc : PowerSpace Q e o K r C')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (formula : ∀ x y u v h, R' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f I' x v → AreaOutput Q e o f J' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) :
    ∀ x y, U' x y ↔ ∃ u v h p q d, AreaOutput Q e o f A' x u ∧
      AreaOutput Q e o f B' x v ∧ AreaOutput Q e o f C' x h ∧
      IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
      IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
  intro x y
  have carry : ∀ z u v h, U' x z → AreaOutput Q e o f A' x u →
      AreaOutput Q e o f B' x v → AreaOutput Q e o f C' x h →
      ∃ p q d, IntrinsicSum Q z z p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
    intro z u v h xz xu xv xh
    obtain ⟨a,xa⟩ := kt.total x
    obtain ⟨b,zb⟩ := kt.total z
    obtain ⟨i,ui⟩ := kt.total u
    obtain ⟨j,vj⟩ := kt.total v
    obtain ⟨k,hk⟩ := kt.total h
    have rev := hs_action_reverse kt
    have inv : ∀ x y, T' x y ↔ Reverse T' y x := fun _ _ => Iff.rfl
    obtain ⟨l,m,n,bb,ij,mk,ln⟩ := formula a b i j k ((pass x z a b xa zb).mp xz)
      (particle_closure_move w kc lp kt rev inv areaT ah xa ui xu)
      (particle_closure_move w kc lp kt rev inv areaT bi xa vj xv)
      (particle_closure_move w kc lp kt rev inv areaT cj xa hk xh)
    obtain ⟨p,pl⟩ := kt.onto l
    obtain ⟨q,qm⟩ := kt.onto m
    obtain ⟨d,dn⟩ := kt.onto n
    obtain ⟨_,_,add,_⟩ := hs_action_linear w kc lp rev
    exact ⟨p,q,d,add zb zb pl bb,add ui vj qm ij,add qm hk dn mk,add pl dn xa ln⟩
  constructor
  · intro xy
    obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pa x
    obtain ⟨v,xv,_⟩ := particle_area_total w kc two three pb x
    obtain ⟨h,xh,_⟩ := particle_area_total w kc two three pc x
    obtain ⟨p,q,d,sums⟩ := carry y u v h xy xu xv xh
    exact ⟨u,v,h,p,q,d,xu,xv,xh,sums⟩
  rintro ⟨u,v,h,p,q,d,xu,xv,xh,yy,uv,qh,pd⟩
  obtain ⟨z,xz⟩ := ku.total x
  obtain ⟨i,j,k,zz,uv',jh,ik⟩ := carry z u v h xz xu xv xh
  have law := an_group w
  have jq := law.single uv' uv
  have kd := law.single ((ag_rows w jq am_refl am_refl).mp jh) qh
  have ip := law.cancel (an_swap w ((ag_rows w am_refl kd am_refl).mp ik))
    (an_swap w pd) am_refl
  have zy := ri_half_unique w zz yy ip
  exact ku.respects am_refl ((hs_point_rows w kc lp z y).2.mp zy) xz

#print axioms particle_covariance_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

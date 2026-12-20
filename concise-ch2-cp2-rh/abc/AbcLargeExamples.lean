import AbcLargeTerm
import AbcLengthSupply

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The multiplier is chosen before j. The larger summand contains
    d^j and a squarefree factor with j prime visits. -/
theorem abc_large_examples (w : rw_marked Q e o f M D P) {H : X}
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (all : AbcLargeTerm Q e o d k H)
    (hj : rc_count Q e o j) :
    ∃ x u b c n r, AbcRadical Q e o x x ∧ CountLength Q e o x j ∧
      rpow_at Q e o d j u ∧ am_mul Q e o u x b ∧ AbcPoint Q e o e b c n r ∧
      AbcEstimate Q e o c r k H := by
  obtain ⟨x,hx,nx,rad,len⟩ := abc_many_primes w hj
  obtain ⟨u,dj,hu,nu,_⟩ := abc_power w hd nd hj
  obtain ⟨b,hb,ux⟩ := cd_mul w hu hx
  have nb := aq_live w ux nu nx
  have cop : CountCoprime Q e o e b := by
    rintro p hp ⟨z,hz,pz⟩ _
    exact (factor_one w hp hz pz).1
  obtain ⟨c,n,r,point⟩ := abc_point_exists w (count_one w) hb (am_one_live w) nb cop
  obtain ⟨v,hv,ve⟩ := (rc_cases hb).resolve_left nb
  have eb : Within Q e o e b := ⟨v,hv,an_swap w ve⟩
  obtain ⟨t,et,tc⟩ := point.2.2.2.2.2.2.1
  have hc := count_add w (count_one w) hb point.2.2.2.2.2.1
  have xb : CountDvd Q e o x b := ⟨u,hu,aq_comm w ux (cd_axis w hx)⟩
  have bt : CountDvd Q e o b t := ⟨e,count_one w,aq_comm w et (cd_axis w hb)⟩
  have xn := cd_trans w (cd_trans w xb bt) (show CountDvd Q e o t n from ⟨c,hc,tc⟩)
  exact ⟨x,u,b,c,n,r,rad,len,dj,ux,point,all e b c n r x x j u b point eb hx xn rad len dj ux
    (abc_within_self w b)⟩

#print axioms abc_large_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

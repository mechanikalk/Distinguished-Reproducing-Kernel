import RHOblique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f q r t x y z : X} {sign : Bool}
variable {A B C E U : X × X} {R S : (X × X) → (X × X) → Prop}

/-- Compose two rank-one actions by contracting their middle entries.
    This also works when the contraction vanishes. -/
theorem dyad_contract (w : rw_marked Q e o f M D P)
    (first : Dyad Q e o sign A C R) (second : Dyad Q e o sign B E S)
    (cb : hs_form Q e o sign C B x) (scale : hs_smul Q e o x E U) :
    Dyad Q e o sign A U (Chain R S) := by
  refine ⟨first.1,am_closed w scale.1 second.2.1,?_,?_⟩
  · intro F rf
    obtain ⟨V,h⟩ := first.2.2.1 F rf
    obtain ⟨W,g⟩ := second.2.2.1 V (dyad_output w first h)
    exact ⟨W,V,h,g⟩
  rintro F W ⟨V,h,g⟩
  obtain ⟨a,fa,ac⟩ := first.2.2.2 _ _ h
  obtain ⟨b,vb,be⟩ := second.2.2.2 _ _ g
  obtain ⟨_,ax,_⟩ := am_total w (hs_axis w fa) x
  have ab := am_move w ax am_refl am_refl (hs_unique w (hs_first w cb ac.1 ac.2 ax) vb)
  exact ⟨a,fa,carrier_factor w ab scale be⟩

theorem dyad_pair_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (first : Dyad Q e o sign A C R) (second : Dyad Q e o sign B E S)
    (cb : hs_form Q e o sign C B x) (ea : hs_form Q e o sign E A y)
    (xy : am_mul Q e o x y z) :
    CarrierTrace Q e o f (Chain R S) r ↔ r = z := by
  obtain ⟨U,scale⟩ := carrier_scale w (hs_axis w cb) E
  exact dyad_close w pin ⟨U,dyad_contract w first second cb scale,
    hs_first w ea scale.1 scale.2 xy⟩

/-- The trace of the product of the two opposite oblique projections
    is the reciprocal of the ordinary two-point reading. -/
theorem oblique_norm_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o sign A.1 A.2 B.1 B.2 q t)
    (live : ¬ hs_form Q e o sign A B o) :
    CarrierTrace Q e o f (Chain (Oblique Q e o sign A B) (Oblique Q e o sign B A)) r ↔
      am_mul Q e o r t e := by
  obtain ⟨⟨c,d,a,b,ab,ba,aa,bb,_,l,cd,prod,_,tl⟩,_⟩ :=
    (gram_read (A₁:=A) (A₂:=B) w).mp read
  have nc : ¬ SameRow Q c o := fun h => live ((hs_zero w ab).mp h)
  have nd : ¬ SameRow Q d o := fun h => nc ((aq_star_zero w (hs_adjoint w ab ba)).mp h)
  obtain ⟨C,i,ic,ia,first⟩ := oblique_dyad w ab nc
  obtain ⟨E,j,jd,jb,second⟩ := oblique_dyad w ba nd
  obtain ⟨x,ix,_⟩ := am_total w (ad_axis w ic) a
  obtain ⟨y,jy,_⟩ := am_total w (ad_axis w jd) b
  obtain ⟨k,ij,_⟩ := am_total w (ad_axis w ic) j
  obtain ⟨z,kl,_⟩ := am_total w (am_closed w ij (ad_axis w jd)) l
  have xy := aq_quad w ij prod ix jy kl
  have inv := aq_quad w ic jd ij cd am_one_left
  have zt := am_compose w kl (aq_comm w tl (am_closed w prod (hs_axis w bb))) inv
  refine (dyad_pair_trace w pin first second (hs_first w aa ia.1 ia.2 ix)
    (hs_first w bb jb.1 jb.2 jy) xy).trans ?_
  constructor
  · intro eq
    subst r
    exact zt
  intro rt
  have nt : ¬ SameRow Q t o := fun h => am_one_live w ((am_zero w zt).mpr (.inr h))
  exact pin (rw_exact pin (ad_axis w zt))
    ((am_cancel w nt (am_reverse w rt) (am_reverse w zt)).mpr am_refl)

#print axioms dyad_contract
#print axioms dyad_pair_trace
#print axioms oblique_norm_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

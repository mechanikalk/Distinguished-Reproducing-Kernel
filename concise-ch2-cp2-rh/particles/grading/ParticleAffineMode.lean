import ParticleAffineFlux

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Constant measured increments are equivalent to vanishing of
    the two highest radial coefficients. The initial step detects
    the linear coefficient separately. -/
theorem particle_affine_coordinates (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (coord : DegreeCoordinates Q e o h p a b c d I J N W) :
    ((∃ s, IntrinsicSum Q I s J ∧ IntrinsicSum Q J s N ∧ IntrinsicSum Q N s W) ↔
      SameRow Q c o ∧ SameRow Q d o) ∧ (SameRow Q I J ↔ SameRow Q b o) := by
  obtain ⟨x,y,u,v,j,ix,ju,nv,xy,yd,uj,tx,ty⟩ := particle_increments w two three third twice coord
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have nt := roc_live w (rc_succ (count_one w) two) three
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨s,is',js,ns⟩
    have xs := law.cancel ix is' am_refl
    have us := law.cancel ju js am_refl
    have vs := law.cancel nv ns am_refl
    have yo := law.cancel xy (zero x).2 (am_trans us (am_rev xs))
    have jo := law.cancel uj (zero u).2 (am_trans vs (am_rev us))
    exact ⟨(am_zero w ty).mpr (.inr yo),am_trans ((rc_add_zero w yo).mp (an_swap w yd)) jo⟩
  · rintro ⟨co,dz⟩
    have yo := ((am_zero w ty).mp co).resolve_left nt
    have jo := am_trans (am_rev ((rc_add_zero w dz).mp yd)) yo
    have xu := (rc_add_zero w yo).mp xy
    have uv := (rc_add_zero w jo).mp uj
    exact ⟨x,ix,(ag_rows w am_refl xu am_refl).mpr ju,
      (ag_rows w am_refl (am_trans xu uv) am_refl).mpr nv⟩
  · intro ij
    exact (am_zero w tx).mpr (.inr (law.cancel ix (zero I).2 (am_rev ij)))
  intro bo
  exact (rc_add_zero w (((am_zero w tx).mp bo).resolve_left nt)).mp ix

/-- Among normalized exchange modes, the constant-step profiles
    are selected by the first two flux steps. The constant profile
    is precisely the case where the first step is blank. -/
theorem particle_affine_mode (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (unit : SameRow Q I e) (mode : ExchangeMode Q e o K U t U k k t l I J N W) :
    ((∃ d, IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W) ↔
      SameRow Q l o ∨ SameRow Q l t) ∧ (SameRow Q I J ↔ SameRow Q l o) := by
  obtain ⟨_,_,_,radial,coord⟩ := particle_exchange_normal w kc lp two three four third twice neg rt unit mode
  have flux := (particle_mode_unit w kc lp two three four third twice am_refl neg).mp radial
  obtain ⟨steps,initial⟩ := particle_affine_coordinates w two three third twice coord
  obtain ⟨labels,blank⟩ := particle_affine_flux w two three four flux
  exact ⟨steps.trans labels,initial.trans blank⟩

/-- The unit-order mode reads a half at the second component,
    a blank at the third and the opposite half at the fourth. -/
theorem particle_half_mode (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (unit : SameRow Q I e) (mode : ExchangeMode Q e o K U t U k k t l I J N W)
    (lt : SameRow Q l t) :
    IntrinsicSum Q J J e ∧ SameRow Q N o ∧ IntrinsicSum Q J W o := by
  obtain ⟨x,ix,jx,nx⟩ :=
    (particle_affine_mode w kc lp two three four third twice neg rt unit mode).1.mpr (.inr lt)
  obtain ⟨_,_,_,radial,coord⟩ := particle_exchange_normal w kc lp two three four third twice neg rt unit mode
  have flux := (particle_mode_unit w kc lp two three four third twice am_refl neg).mp radial
  obtain ⟨_,_,_,_,_,iu,_,_,_,_,_,tu,_⟩ := particle_increments w two three third twice coord
  have law := an_group w
  have tx := am_move w tu am_refl (law.cancel iu ix am_refl) am_refl
  have xx := particle_half_step w two three neg flux.1 lt tx
  have ex := (ag_rows w unit am_refl am_refl).mp ix
  have jz := particle_regroup w ex xx neg
  have no := law.single jx jz
  have xw := (rc_add_zero w no).mp (an_swap w nx)
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  exact ⟨az_rotate w jz (an_swap w ex) (zero e).1,no,(ag_rows w am_refl xw am_refl).mp jz⟩

#print axioms particle_affine_coordinates
#print axioms particle_affine_mode
#print axioms particle_half_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

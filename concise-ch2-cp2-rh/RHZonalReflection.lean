import RHZonalCasimir

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- An unordered split of the recovered unit suffices. Equality of
    just the first coefficient determines that split up to exchange. -/
theorem zonal_fibre (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hs : Casimir Q e o s c) (hu : Casimir Q e o u d)
    (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ca : ZCoeff Q e o c e a) (db : ZCoeff Q e o d e b) :
    (a = b ↔ c = d) ∧ (c = d ↔ s = u ∨ IntrinsicSum Q s u e) := by
  constructor
  · constructor
    · intro eq
      subst b
      obtain ⟨x,ax,cx⟩ := zonal_linear w pin rc ca
      obtain ⟨y,ay,dy⟩ := zonal_linear w pin rd db
      have cy := (ag_rows w am_refl ((an_group w).single ax ay) am_refl).mp cx
      exact pin (rw_exact pin rd) (an_unique w (an_swap w cy) (an_swap w dy))
    intro eq
    subst d
    exact zcoeff_single w pin ca db
  constructor
  · intro eq
    subst d
    obtain ⟨t,p,x,y,st,sp,px,xx,yy⟩ := hs
    obtain ⟨v,q,i,j,uv,uq,qi,ii,jj⟩ := hu
    have xi := ri_half_unique w xx ii (ri_half_unique w yy jj am_refl)
    have pi := (ag_rows w am_refl xi am_refl).mp px
    have qp := an_unique w (an_swap w qi) (an_swap w pi)
    have rv := az_diff_axis w (ad_axis w uq) am_unit uv
    have vu := aq_comm w (am_move w uq am_refl am_refl qp) rv
    rcases split_fibre w pin st uv sp vu with su|sv
    · exact .inl su
    subst v
    exact .inr (an_swap w uv)
  intro either
  obtain ⟨v,q,i,j,uv,uq,qi,ii,jj⟩ := hu
  obtain ⟨x,_,one⟩ := casimir_total w pin (ad_axis w uq)
  have eq := (one d).mp ⟨v,q,i,j,uv,uq,qi,ii,jj⟩
  refine Eq.trans ((one c).mp ?_) eq.symm
  rcases either with su|su
  · subst s
    exact hs
  obtain ⟨t,p,h,r,st,sp,ph,hh,rr⟩ := hs
  have tu := (an_group w).cancel st su am_refl
  exact ⟨s,p,h,r,an_swap w su,
    aq_comm w (am_move w sp am_refl tu am_refl) (ad_axis w uq),ph,hh,rr⟩

/-- Which of these implications requires more than the normalized
    radial equation? For nonreal s every displayed test is equivalent. -/
theorem zonal_critical (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hc : Casimir Q e o s c) (nr : ¬ am_star Q e o s s) (rc : Aligned Q e c)
    (path : ZCoeff Q e o c e a) :
    (am_star Q e o a a ↔ Critical Q e o s) ∧
    ((∀ j b, ZCoeff Q e o c j b → am_star Q e o b b) ↔ Critical Q e o s) := by
  have iff : am_star Q e o c c ↔ Critical Q e o s :=
    ⟨fun r => ((casimir_real w pin hc).mp r).resolve_left nr,
      fun line => (casimir_real w pin hc).mpr (.inr line)⟩
  have first := (zonal_first_real w pin rc path).trans iff
  exact ⟨first,fun all => first.mp (all e a path),
    fun line _ _ => zonal_coeff_real w (iff.mpr line)⟩

#print axioms zonal_fibre
#print axioms zonal_critical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

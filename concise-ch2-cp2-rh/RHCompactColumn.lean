import RHOrthogonal
import RHPolarRows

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

/-- Compact quadrance detects equality of the complete incidence columns.
    The scale is immaterial. No coordinate of either point is prescribed. -/
theorem compact_column_iff (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o true a x b y q t) :
    SameRow Q q o ↔ SamePolar Q e o true a x b y := by
  have src := read
  obtain ⟨i,_,_,_,_,_,xx,yy,_,_,ij,_,nz,_⟩ := src
  have ni : ¬ SameRow Q i o := fun h => nz ((am_zero w ij).mpr (.inl h))
  obtain ⟨k,c,u,d,v,_,l,⟨kb,ky,cd,uv,vy⟩,_,cv,_,vv,_,_,ql,_⟩ := hs_projection w read xx
  constructor
  · intro zero
    have lo := ((hs_div_zero w ql).mp zero).resolve_right ni
    obtain ⟨dz,vz⟩ := (hs_anisotropic w).mp ((hs_zero w vv).mp lo)
    have ka := am_move w kb am_refl am_refl ((rc_add_zero w dz).mp cd)
    have kx := am_move w ky am_refl am_refl ((rc_add_zero w vz).mp uv)
    have nk : ¬ SameRow Q k o := fun z => ni ((hs_zero w xx).mpr ((hs_anisotropic w).mpr
      ⟨(am_zero w ka).mpr (.inl z),(am_zero w kx).mpr (.inl z)⟩))
    exact fun g z => (polar_of_multiple (sign:=true) w (hs_args w yy).1 nk ka kx g z).symm
  intro same
  have xv := hs_swap w ((same d v).mpr vy) am_star_zero
  have lo := hs_unique w (hs_add w cv vv cd uv
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1) xv
  exact (hs_div_zero w ql).mpr (.inl lo)

/-- With distinct rows the same test fixes the scalar itself. -/
theorem exact_column_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o true a x b y q t) :
    q = o ↔ SamePolar Q e o true a x b y :=
  Iff.trans ⟨fun h => by cases h; exact am_refl, pin (rw_exact pin (am_null w))⟩ (compact_column_iff w read)

#print axioms compact_column_iff
#print axioms exact_column_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

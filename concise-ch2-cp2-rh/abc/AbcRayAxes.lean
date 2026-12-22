import AbcRayStep
import AbcRayStart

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

variable {A C E G Z : X}

/-- At one squared height the first root and the height root give
    two powers at exactly the same distance on opposite sides. -/
def AbcRayAxes (Q : X → X → Prop) (e o q A C : X) : Prop :=
  ∃ u z a b x y, rc_count Q e o u ∧ rc_count Q e o z ∧
    am_mul Q e o u u A ∧ am_mul Q e o z z C ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
    rpow_at Q e o a q x ∧ rpow_at Q e o b q y ∧ IntrinsicSum Q y u z ∧ IntrinsicSum Q z u x

theorem abc_ray_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dq : am_mul Q e o d q h)
    (old : AbcRayAxes Q e o q A C) (AC : IntrinsicSum Q A C Z) (ZZ : am_mul Q e o Z Z G)
    (prod : am_mul Q e o A C r) (dr : am_mul Q e o d r s) (ds : am_mul Q e o d s E) :
    AbcRayAxes Q e o h E G := by
  obtain ⟨u,z,a,b,x,y,hu,hz,uu,zz,ha,hb,ax,by',yu,zu⟩ := old
  obtain ⟨U,X',Y,hU,hZ,UU,ZZ',xx,yy,YU,ZU⟩ :=
    abc_ray_step w two AC ZZ prod dr ds hu hz uu zz (abc_power_count w hb by') yu zu
  have qq := (ri_double w two).mp dq
  exact ⟨U,Z,a,b,X',Y,hU,hZ,UU,ZZ',ha,hb,rpow_add w ax ax qq xx,
    rpow_add w by' by' qq yy,YU,ZU⟩

/-- The original height divides the first leg of its symmetric image. -/
theorem abc_ray_below (w : rw_marked Q e o f M D P)
    (choice : AbcMirrorChoice Q e o k c C) : Within Q e o c C := by
  obtain ⟨_,_,_,_,_,_,cd,point,_,_,z,h,u,_,_,_,_,_,hz,hh,ch,⟨b,hb,_,ub⟩,zz,
    _,_,_,_,_,_,_,_,_,_,_,_,out,legs,_⟩ := choice
  have nu : ¬ SameRow Q u o := fun uo => out.2.2.1 ((am_zero w legs.2.2.2.1).mpr (.inl uo))
  obtain ⟨_,hg,dg⟩ := divisor_within w (abc_positive w point).1 nu ⟨h,hh,ch⟩
  exact within_trans w (show Within Q e o c u from
    ⟨_,hg,(ag_rows w cd am_refl am_refl).mpr dg⟩)
    (within_trans w ⟨b,hb,ub⟩ (count_square_bound w hz zz))

/-- Fix the first translated index before any selected height. -/
theorem abc_ray_seed (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hj : rc_count Q e o j)
    (index : AbcMirrorIndex Q e k j) (pick : AbcEarlyHeight Q e o k c) :
    ∃ A B C, AbcFirstPoint Q e o d j A B C ∧ Within Q e o c C ∧ AbcRayAxes Q e o d A C := by
  obtain ⟨C,choice⟩ := abc_mirror_choice w pick
  obtain ⟨A,B,u,z,a,b,x,y,hit,hu,hz,uu,zz,ha,hb,aa,bb,yu,zu⟩ :=
    abc_ray_start w two (abc_mirror_pick w hj index choice)
  exact ⟨A,B,C,hit,abc_ray_below w choice,u,z,a,b,x,y,hu,hz,uu,zz,ha,hb,
    rpow_succ (rpow_one w (cd_axis w ha)) two aa,rpow_succ (rpow_one w (cd_axis w hb)) two bb,yu,zu⟩

#print axioms AbcRayAxes
#print axioms abc_ray_double
#print axioms abc_ray_below
#print axioms abc_ray_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

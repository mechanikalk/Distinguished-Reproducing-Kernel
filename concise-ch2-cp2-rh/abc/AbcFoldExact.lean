import AbcFoldPair
import AbcFoldRough
import AbcFoldBase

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

variable {B H : X}

/-- Every small prime hits the difference. Splitting the full
    radical at that cutoff therefore gives an exact product. -/
theorem abc_fold_exact (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (base : AbcFoldBase Q e o H B) (cut : AbcFoldPrefix Q e o H B)
    (point : AbcPoint Q e o x y z m s) (pair : AbcFoldPair Q e o H d x z)
    (rough : AbcFoldRough Q e o H m t) : am_mul Q e o B t s := by
  obtain ⟨hz,_,hm,nm,hs,_⟩ := abc_positive w point
  have rad := point.2.2.2.2.2.2.2
  have hit {p : X} (hp : CountPrime Q e o p) (pm : CountDvd Q e o p m) : CountDvd Q e o p s :=
    (rad.2 s hs).mp (cd_self w hs) p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pm
  have Bs : CountDvd Q e o B s := by
    obtain ⟨_,xy,prod⟩ := point.2.2.2.2.2.2.1
    refine (base.2 s hs).mpr ?_
    intro p hp low
    have py := abc_fold_small w point pair hp.1 hp.2.1 low
    exact hit hp ((abc_support_product w point.1 point.2.1 hz xy prod hp).mpr (.inr (.inl py)))
  obtain ⟨v,hv,Bv⟩ := Bs
  have tv : CountDvd Q e o t v := by
    refine (rough.2 v hv).mpr ?_
    intro p hp pm high
    exact (count_euclid w hp cut.1 hv Bv (hit hp pm)).resolve_left
      fun pB => read_no_back w high ((cut.2.2 p hp).mp pB)
  obtain ⟨u,_,_,_,uniq,all⟩ := abc_fold_rough w hH cut hm nm rad
  obtain ⟨a,_,Bt⟩ := cd_mul w cut.1 rough.1
  have Bu := am_move w Bt am_refl (am_rev (uniq t rough)) am_refl
  have vt := abc_dvd_cancel w cut.2.1 Bv Bt (all a Bu) hv
  exact am_move w Bv am_refl (cd_antisymm w vt tv) am_refl

#print axioms abc_fold_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

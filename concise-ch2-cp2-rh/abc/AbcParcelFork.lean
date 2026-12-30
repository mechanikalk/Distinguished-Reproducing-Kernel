import AbcParcelCover
import AbcParcelSplit
import AbcParcelJoin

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

variable {H W K E B U V L : X}

/-- In the branch that drops p, spend one factor B from the allowed
    remainder. In the other branch retain D and divide the height
    ceiling by B+1. A single digit records which branch was used. -/
theorem abc_parcel_fork (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BE : IntrinsicSum Q B e E)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a) (pa : am_mul Q e o p a s)
    (hU : rc_count Q e o U) (BU : am_mul Q e o B U W)
    (hV : rc_count Q e o V) (EV : am_mul Q e o E V H)
    (hK : rc_count Q e o K) (dk : am_mul Q e o d K L)
    (short : AbcParcelCover Q e o a H U K)
    (low : AbcParcelCover Q e o s V W K) : AbcParcelCover Q e o s H W L := by
  obtain ⟨D',hD,BD,split⟩ := abc_parcel_split w hp ha pa hB nB
  obtain ⟨S,left,shorter⟩ := short
  obtain ⟨T,right,lower⟩ := low
  refine ⟨_,abc_parcel_join w two hK dk left (abc_parcel_map w right D'),?_⟩
  intro x hit xH
  rcases split x hit with ⟨u,z,hu,uB,uz,az⟩|⟨z,Dz,sz⟩
  · have zx := divisor_within w az.1 hit.2.1 ⟨u,hu,aq_comm w uz (cd_axis w az.1)⟩
    obtain ⟨y,sy,hy,v,hv,vU,yv⟩ := shorter z az (within_trans w zx xH)
    obtain ⟨r,hr,uv⟩ := cd_mul w hu hv
    have ry := am_compose w uv (aq_comm w yv (cd_axis w hv)) uz
    exact ⟨y,.inl sy,hy,r,hr,abc_mul_mono w hu hU uB vU uv BU,aq_comm w ry (cd_axis w hy)⟩
  have hE := rc_succ hB BE
  obtain ⟨l,_,Ez⟩ := cd_mul w hE sz.1
  have lx := abc_mul_mono w hE sz.1 (abc_occurrence_succ w BD BE) (abc_within_self w z) Ez Dz
  have zV := (abc_order w sz.1 hV).resolve_right fun Vz =>
    read_no_back w ((abc_dilate w hV sz.1 hE (roc_live w hB BE) EV Ez).mp Vz)
      (within_trans w lx xH)
  obtain ⟨y,ty,hy,v,hv,vW,yv⟩ := lower z sz zV
  obtain ⟨r,hr,Dy⟩ := cd_mul w hD hy
  exact ⟨r,.inr ⟨y,ty,Dy⟩,hr,v,hv,vW,am_compose w Dy yv Dz⟩

#print axioms abc_parcel_fork
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

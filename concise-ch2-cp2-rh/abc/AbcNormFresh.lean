import AbcRightLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n r s t x y z : X}

/-- The product of the legs is d times n(a+c). Any common divisor
    of n(a+c) and z would therefore divide both x²y² and z². -/
theorem abc_norm_fresh (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (plus : IntrinsicSum Q a c l)
    (bl : am_mul Q e o b l x) (ac : am_mul Q e o a c t)
    (dt : am_mul Q e o d t y) (hd : rc_count Q e o d)
    (out : AbcPoint Q e o i j k m s) (legs : AbcLegs Q e o i j k x y z)
    (nl : am_mul Q e o n l h) :
    CountCoprime Q e o h z ∧ ∃ v, am_mul Q e o x y v ∧ am_mul Q e o d h v := by
  obtain ⟨hc,_,hn,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,_,_,⟨_,ab,pc⟩,_⟩ := point
  obtain ⟨_,nk,_⟩ := abc_positive w out
  obtain ⟨hi,hj,_,_,cop,sum,⟨u,ij,_⟩,_⟩ := out
  obtain ⟨hx,_,hz,xx,yy,zz⟩ := legs
  have uk := abc_split_coprime w hi hj nk cop sum ij
  have hl := count_add w ha hc plus
  have ht := count_mul w ha hc ac
  have hh := count_mul w hn hl nl
  have tb := am_compose w (aq_comm w ac (cd_axis w hc)) ab (aq_comm w pc (cd_axis w hc))
  have xt := am_compose w (aq_comm w bl (cd_axis w hl)) (aq_comm w tb (cd_axis w hb))
    (aq_comm w nl (cd_axis w hl))
  obtain ⟨v,hv,dh⟩ := cd_mul w hd hh
  have yx := am_compose w dt (aq_comm w xt (cd_axis w ht)) dh
  have xy := aq_comm w yx (cd_axis w hx)
  have hu : CountDvd Q e o h u :=
    cd_trans w (show CountDvd Q e o h v from ⟨d,hd,aq_comm w dh (cd_axis w hh)⟩)
      ⟨v,hv,aq_quad w xx yy xy xy ij⟩
  exact ⟨fun p hp ph pz => uk p hp (cd_trans w ph hu) (cd_trans w pz ⟨z,hz,zz⟩),v,xy,dh⟩

#print axioms abc_norm_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BNReturn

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
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Scaling a division together with its modulus keeps the
    quotient and multiplies the remainder by the scale. -/
theorem bw_divide (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ap : am_mul Q e o a p l) (ax : am_mul Q e o a x T)
    (ar : am_mul Q e o a r R) (div : CountDivision Q e o p x q r) :
    CountDivision Q e o l T q R := by
  obtain ⟨hq,hr,⟨b,hb,nb,rb⟩,u,pq,ur⟩ := div
  obtain ⟨B,hB,ab⟩ := cd_mul w ha hb
  obtain ⟨U,au,_⟩ := am_total w (cd_axis w ha) u
  exact ⟨hq,count_mul w ha hr ar,⟨B,hB,aq_live w ab na nb,ag_distrib w rb ar ab ap⟩,
    U,am_compose w ap pq au,ag_distrib w ur au ar ax⟩

theorem bw_scale (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (ap : am_mul Q e o a p l)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v) :
    CongruentCount Q e o l u v ↔ CongruentCount Q e o p x y := by
  have hl := count_mul w ha hp ap
  constructor
  · rintro ⟨_,_,_,left,right⟩
    obtain ⟨_,r,first⟩ := residue_exists w hx hp np
    obtain ⟨_,s,second⟩ := residue_exists w hy hp np
    obtain ⟨R,_,ar⟩ := cd_mul w ha first.2.1
    obtain ⟨S,_,as'⟩ := cd_mul w ha second.2.1
    have eq := am_trans (residue_unique w hl (bw_divide w ha na ap ax ar first) left).2
      (residue_unique w hl right (bw_divide w ha na ap ay as' second)).2
    exact ⟨_,_,_,residue_move w first ((am_cancel w na ar as').mpr eq),second⟩
  rintro ⟨_,_,r,first,second⟩
  obtain ⟨R,_,ar⟩ := cd_mul w ha first.2.1
  exact ⟨_,_,R,bw_divide w ha na ap ax ar first,bw_divide w ha na ap ay ar second⟩

#print axioms bw_divide
#print axioms bw_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

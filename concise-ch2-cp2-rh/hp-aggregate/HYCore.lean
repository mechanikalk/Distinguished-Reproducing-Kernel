import HXReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U N B : (X × (α → X)) × (X × (α → X))}

/-- A missed direction stays perpendicular to a scaled column, even
    when the two presentations use different tables. -/
theorem hy_seen (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    {T : (α → X) → Prop} {L A : X × (α → X)}
    (seen : HOSeen Q e o F T L) (valid : Aligned Q e A.1)
    (scale : ∀ Y : X × (α → X), Aligned Q e Y.1 → ∀ x y,
      HTRead Q e o F L Y x → HTRead Q e o F A Y y → am_mul Q e o a x y) :
    HOSeen Q e o F T A := by
  refine ⟨valid,?_⟩
  intro Y ry miss t ya
  obtain ⟨_,yl⟩ := ht_read_total (A:=Y) (B:=L) w idx ry seen.1
  obtain ⟨_,ly⟩ := ht_read_total (A:=L) (B:=Y) w idx seen.1 ry
  obtain ⟨_,ay⟩ := ht_read_total (A:=A) (B:=Y) w idx valid ry
  have zero := (aq_star_zero w (ht_read_star w idx yl ly)).mpr (seen.2 Y ry miss _ yl)
  exact (aq_star_zero w (ht_read_star w idx ay ya)).mpr
    ((am_zero w (scale Y ry _ _ ly ay)).mpr (.inr zero))

/-- A scaled test of a determined state remains determined. Padding
    recovers each slot. Reversing the pairs moves the common factor to
    the test side, where it commutes with the observers' factor. -/
theorem hy_keep (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HMCore Q e o F R N U) (valid : HTValid Q e B)
    (scale : ∀ Y, HTValid Q e Y → HMRead Q e o F a U B Y) :
    HMCore Q e o F R N B := by
  have ru := ho_valid one.1
  let A : X × (α → X) := (o,fun _ => o)
  have pad := ht_pad (A:=A) w idx ru am_refl (am_null w)
  have put := ht_pad (A:=A) w idx valid am_refl (am_null w)
  refine ⟨⟨hy_seen (a:=a) w idx one.1.1 valid.1 ?_,
    hy_seen (a:=a) w idx one.1.2 valid.2 ?_⟩,?_⟩
  · intro Y ry x y uy by'
    exact scale (Y,A) ⟨ry,am_null w⟩ x y (pad.1 Y x uy) (put.1 Y y by')
  · intro Y ry x y uy by'
    exact scale (A,Y) ⟨am_null w,ry⟩ x y (pad.2 Y x uy) (put.2 Y y by')
  intro b Y Z ry rz tests x y yb zb
  obtain ⟨_,yu⟩ := ht_pair_total w idx (ho_valid ry) ru
  obtain ⟨_,zu⟩ := ht_pair_total w idx (ho_valid rz) ru
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru (ho_valid ry)
  obtain ⟨_,by'⟩ := ht_pair_total w idx valid (ho_valid ry)
  have ay := scale Y (ho_valid ry) _ _ uy by'
  obtain ⟨c,rc,star,_⟩ := am_star_total w (ad_axis w ay)
  have flip : ∀ W, HTValid Q e W → ∀ u v,
      HTPair Q e o F W U u → HTPair Q e o F W B v → am_mul Q e o c u v := by
    intro W validW u v wu wb
    obtain ⟨_,uw⟩ := ht_pair_total w idx ru validW
    obtain ⟨_,bw⟩ := ht_pair_total w idx valid validW
    obtain ⟨_,cu,_⟩ := am_total w rc u
    have corr := ac_star_product w star (ht_pair_star w idx uw wu) (scale W validW _ _ uw bw) cu
    exact am_move w cu am_refl am_refl (am_star_congr w corr (ht_pair_star w idx bw wb) am_refl)
  exact packet_commute w (flip _ (ho_valid ry) _ _ yu yb)
    (one.2 b Y Z ry rz tests _ _ yu zu) (flip _ (ho_valid rz) _ _ zu zb)

#print axioms hy_seen
#print axioms hy_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

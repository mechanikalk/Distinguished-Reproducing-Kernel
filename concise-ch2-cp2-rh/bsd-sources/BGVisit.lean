import BGClosed
import BPFinite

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Every visit forced by repeated contact is accepted by any family
    containing the initial row and closed under finite lines. The
    visit itself does not ask for rationality of any intermediate point. -/
theorem bg_visit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (curve : BSDCubic Q e o K L i p n c)
    (ept : BJPoint Q e o c e q) (visit : BPVisit Q e o n q c x U)
    {S₀ : X → Prop} (closed : BGClosed Q e o n c S₀) (start : S₀ e) :
    BJPoint Q e o c x U ∧ S₀ x := by
  have rn := zr_add w ept.1 ept.1 two
  refine visit (fun x U => BJPoint Q e o c x U ∧ S₀ x) ⟨ept,start⟩ ?_
  rintro y V m d l u z Z ⟨pt,keep⟩ tan left right onZ yy lz mm
  have live := bp_contact_live w curve.1 pt.2.2 tan
  obtain ⟨_,rm',_,uniq⟩ := bp_slope_contact w pt.1 pt.2.1 live
  have rm := zr_mul w ept.1 rm' (am_move w am_one_left am_refl am_refl (uniq m tan))
  have rz := zr_sub w (zr_mul w rm rm mm) (zr_add w pt.1 pt.1 yy) lz
  obtain ⟨_,_,yr,mr,sd⟩ := left
  have rd := zr_sub w pt.2.1 (zr_mul w rm (zr_add w pt.1 rn yr) mr) sd
  have out : BJPoint Q e o c z Z := ⟨rz,bp_rational_line w rn rm rd rz right,onZ⟩
  exact ⟨out,closed y V y V z Z pt pt out
    ⟨m,l,u,yy,lz,mm,.inr ⟨am_refl,tan⟩⟩ keep keep⟩

#print axioms bg_visit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

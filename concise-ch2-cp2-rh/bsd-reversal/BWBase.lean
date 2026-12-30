import BWImage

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

/-- In either direction the two positions have product a*d².
    Allowing a in the square test is precisely the freedom to
    pass to the other position. -/
theorem bw_base (w : rw_marked Q e o f M D P)
    (ha : ZRational Q e o a) (na : ¬ SameRow Q a o) (hd : ZRational Q e o d)
    (ad : am_mul Q e o a d A) (Ad : am_mul Q e o A d J)
    (rs : am_mul Q e o R S J) (nr : ¬ SameRow Q R o)
    (hs : ZRational Q e o S) (ns : ¬ SameRow Q S o) :
    BNBase Q e o a R ↔ BPSquare Q e o R ∨ BPSquare Q e o S := by
  have hA := zr_mul w ha hd ad
  obtain ⟨t,aa,_⟩ := am_total w (zr_axis w hA) A
  have aJ := bhc_assoc w ad (aq_comm w Ad (zr_axis w hd)) (aq_comm w aa (zr_axis w hA))
  have sq := bn_square w
  have hit : BPSquare Q e o t := ⟨A,hA,aa⟩
  constructor
  · rintro (yes|⟨p,ar,pass⟩)
    · exact .inl yes
    obtain ⟨v,hv,vv⟩ := id pass
    exact .inr ((sq.2 _ _ _ (zr_mul w hv hv vv) (aq_live w ar na nr)
      pass (am_compose w ar rs aJ)).mpr hit)
  rintro (yes|yes)
  · exact .inl yes
  obtain ⟨p,ar,_⟩ := am_total w (zr_axis w ha) R
  exact .inr ⟨p,ar,(sq.2 _ _ _ hs ns yes
    (aq_comm w (am_compose w ar rs aJ) (zr_axis w hs))).mpr hit⟩

/-- Negating the coefficient three negates the product as well. -/
theorem bw_opposite (w : rw_marked Q e o f M D P)
    (qa : IntrinsicSum Q q a o) (qd : am_mul Q e o q d A)
    (Ad : am_mul Q e o A d J) (jf : IntrinsicSum Q J F o)
    (hd : ZRational Q e o d) :
    ∃ B, am_mul Q e o a d B ∧ am_mul Q e o B d F := by
  have grp := an_group w
  have ax := az_diff_axis w (ad_axis w qd) (am_null w) qa
  obtain ⟨B,ad,_⟩ := am_total w ax d
  obtain ⟨_,bd,_⟩ := am_total w (am_closed w ad (zr_axis w hd)) d
  have ab := ad_right w grp qa qd ad am_zero_left
  have eq := grp.cancel (ad_right w grp ab Ad bd am_zero_left) jf am_refl
  exact ⟨B,ad,am_move w bd am_refl am_refl eq⟩

#print axioms bw_base
#print axioms bw_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

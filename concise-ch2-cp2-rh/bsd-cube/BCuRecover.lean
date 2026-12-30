import BCuLine
import BCuSmooth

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- If the third abscissa returns to the first, the contact equation
    and the nonzero mask rule out a blank ordinate. -/
theorem bcu_returning (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (chord : BCuChord Q e o A B x y u v z t m d)
    (ne : ¬ SameRow Q x u) (xz : SameRow Q x z)
    (yy : IntrinsicSum Q y y r) : ¬ SameRow Q r o := by
  intro ro
  have pt := chord.1
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have yo := ((am_zero w ((ri_double w two).mpr yy)).mp ro).resolve_left (ri_two_live w two)
  obtain ⟨a,xx,_⟩ := am_total w (zr_axis w pt.1) x
  obtain ⟨b,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨c,ba⟩ := (an_group w).reversible.toProbeSum.total b a
  have mr := am_move w (am_zero_right w (zr_axis w chord.2.2.2.1))
    am_refl (am_rev ro) am_refl
  exact bcu_smooth w hA hB mask nh pt xx aa ba
    (bcu_contact w hA hB chord ne xz xx aa ba yy mr) yo

theorem bcu_anchor (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (chord : BCuChord Q e o A B x y u v z t m d)
    (ne : ¬ SameRow Q x u) (yb : IntrinsicSum Q y b o)
    (zx : SameRow Q z x) (tb : SameRow Q t b) : False := by
  have left := chord.2.2.2.2.2.1
  have right := chord.2.2.2.2.2.2.2.1
  have yt := bp_ordinate w left (bcu_at_move w right am_refl am_refl zx am_refl)
  have yy := (ag_rows w am_refl (am_rev (am_trans yt tb)) am_refl).mp yb
  exact bcu_returning w hA hB mask nh chord ne (am_rev zx) yy am_refl

theorem bcu_tangent (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (first : BCuChord Q e o A B x y u v z t m d)
    (second : BCuChord Q e o A B x y u₁ v₁ z₁ t₁ m₁ d₁)
    (ne : ¬ SameRow Q x u) (ne' : ¬ SameRow Q x u₁)
    (xz : SameRow Q x z) (xz' : SameRow Q x z₁) : SameRow Q m m₁ := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,yy⟩ := plus y y
  have nr := bcu_returning w hA hB mask nh first ne xz yy
  obtain ⟨a,xx,_⟩ := am_total w (zr_axis w first.1.1) x
  obtain ⟨b,aa⟩ := plus a a
  obtain ⟨c,ba⟩ := plus b a
  obtain ⟨s,mr,_⟩ := am_total w (zr_axis w first.2.2.2.1) r
  obtain ⟨s₁,mr',_⟩ := am_total w (zr_axis w second.2.2.2.1) r
  have rr := zr_axis w (zr_add w first.1.2.1 first.1.2.1 yy)
  exact (am_cancel w nr (aq_comm w mr rr) (aq_comm w mr' rr)).mpr ((an_group w).single
    (bcu_contact w hA hB first ne xz xx aa ba yy mr)
    (bcu_contact w hA hB second ne' xz' xx aa ba yy mr'))

/-- A signed output identifies the input, including at a tangent. -/
theorem bcu_recover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (first : BCuChord Q e o A B x y u v z t m d)
    (second : BCuChord Q e o A B x y u₁ v₁ z₁ t₁ m₁ d₁)
    (ne : ¬ SameRow Q x u) (ne' : ¬ SameRow Q x u₁)
    (zz : SameRow Q z z₁) (tt : SameRow Q t t₁) : SameRow Q u u₁ ∧ SameRow Q v v₁ := by
  have eq : SameRow Q m m₁ := by
    rcases hs_row_cases w x z with xz|diff
    · exact bcu_tangent w hA hB mask nh first second ne ne' xz (am_trans xz zz)
    exact bcu_slope w first.1 first.2.2.1 diff first.2.2.2.2.2.1 first.2.2.2.2.2.2.2.1
      second.2.2.2.2.2.1 (bcu_at_move w second.2.2.2.2.2.2.2.1 am_refl am_refl
        (am_rev zz) (am_rev tt))
  obtain ⟨_,_,_,_,_,xy,uv,_,l,r,xu,lz,mm⟩ := first
  obtain ⟨_,_,_,_,_,xy',uv',_,a,b,xu',az,mm'⟩ := second
  have la := (an_group w).cancel ((ag_rows w zz am_refl am_refl).mp (an_swap w lz))
    (an_swap w az) (am_congr w mm mm' eq eq)
  have uu := (an_group w).cancel xu xu' la
  exact ⟨uu,bp_ordinate w (bcu_at_move w uv eq (bcu_intercept w xy xy' eq) uu am_refl) uv'⟩

#print axioms bcu_returning
#print axioms bcu_anchor
#print axioms bcu_tangent
#print axioms bcu_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

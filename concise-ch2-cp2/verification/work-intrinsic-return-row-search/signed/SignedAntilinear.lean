import SignedProjective
import SignedOrientation

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- For a relation on homogeneous points, each legal output has a preimage
    among the legal inputs. The coordinate mirror below supplies these. -/
def hs_onto (Q : X → X → Prop) (e : X) (R : (X × X) → (X × X) → Prop) :=
  ∀ U : X × X, Aligned Q e U.1 → ∃ A : X × X, Aligned Q e A.1 ∧ R A U

theorem hs_mirror_onto (w : rw_marked Q e o f M D P) :
    hs_onto Q e (hs_mirror Q e o f) := by
  intro U ru
  obtain ⟨A,h⟩ := hs_mirror_total w (A := U) ru
  have g := hs_mirror_back w h
  obtain ⟨_,_,_,_,_,ha,_⟩ := h
  exact ⟨A,ha.1.1,g⟩

theorem hs_image_axis (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (au : R A U) (ra : Aligned Q e A.1) : Aligned Q e U.1 := by
  obtain ⟨r,h⟩ := hs_total w sign ra ra A.2 A.2
  exact (hs_args w ((law au au r).mp h)).1

theorem hs_compare (w : rw_marked Q e o f M D P) (sign : Bool)
    (ru : Aligned Q e U.1) (rv : Aligned Q e V.1)
    (test : ∀ B : X × X, Aligned Q e B.1 → ∃ i,
      hs_form Q e o sign B U i ∧ hs_form Q e o sign B V i) :
    SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  obtain ⟨_,_,tp⟩ := hp_resolve w ru U.2
  obtain ⟨_,_,zs⟩ := hp_resolve w rv V.2
  have eq := hp_separate w (sign := sign) tp zs (by
    intro T x i j h tu tv
    obtain ⟨_,bu,bv⟩ := test (T.1,x) h.1.1
    exact am_trans (hs_unique w tu bu) (hs_unique w bv tv))
  exact ⟨eq.1.1,eq.2⟩

theorem hs_add_right (w : rw_marked Q e o f M D P)
    (h : hs_form Q e o sign T U i) (g : hs_form Q e o sign T V j)
    (uv : IntrinsicSum Q U.1 V.1 W.1) (xy : IntrinsicSum Q U.2 V.2 W.2)
    (ij : IntrinsicSum Q i j k) : hs_form Q e o sign T W k := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w (hs_axis w h)
  obtain ⟨b,_,jb,_⟩ := am_star_total w (hs_axis w g)
  obtain ⟨_,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact hs_swap w (hs_add w (hs_swap w h ia) (hs_swap w g jb) uv xy ab)
    (am_star_rev w (ap_star_add w ia jb ij ab))

/-- Reversal and coverage already force additivity. No additive action
    is specified for R. All coordinates of the image are tested. -/
theorem hs_force_sum (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (onto : hs_onto Q e R)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (au : R A U) (bv : R B V) (cw : R C W)
    (ab : IntrinsicSum Q A.1 B.1 C.1) (xy : IntrinsicSum Q A.2 B.2 C.2) :
    IntrinsicSum Q U.1 V.1 W.1 ∧ IntrinsicSum Q U.2 V.2 W.2 := by
  have ru := hs_image_axis w law au ra
  have rv := hs_image_axis w law bv rb
  have rc := hs_image_axis w law cw (an_sum_axis w ra rb ab)
  obtain ⟨i,uv⟩ := (an_group w).reversible.toProbeSum.total U.1 V.1
  obtain ⟨j,pq⟩ := (an_group w).reversible.toProbeSum.total U.2 V.2
  have eq := hs_compare w sign (U := (i,j)) (V := W) (an_sum_axis w ru rv uv) rc (by
    intro T rt
    obtain ⟨F,rf,ft⟩ := onto T rt
    obtain ⟨a,af⟩ := hs_total w sign ra rf A.2 F.2
    obtain ⟨b,bf⟩ := hs_total w sign rb rf B.2 F.2
    obtain ⟨c,sum⟩ := (an_group w).reversible.toProbeSum.total a b
    exact ⟨c,hs_add_right w (W := (i,j)) ((law au ft a).mp af) ((law bv ft b).mp bf) uv pq sum,
      (law cw ft c).mp (hs_add w af bf ab xy sum)⟩)
  exact ⟨(ag_rows w am_refl am_refl eq.1).mp uv,(ag_rows w am_refl am_refl eq.2).mp pq⟩

theorem hs_force_scale (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (onto : hs_onto Q e R) (ra : Aligned Q e A.1)
    (au : R A U) (bv : R B V) (lm : am_star Q e o l m) (la : hs_smul Q e o l A B) :
    hs_smul Q e o m U V := by
  have ru := hs_image_axis w law au ra
  have rv := hs_image_axis w law bv (am_closed w la.1 ra)
  have rm := am_star_axis w (am_star_rev w lm)
  obtain ⟨i,mi,_⟩ := am_total w rm U.1
  obtain ⟨j,mj,_⟩ := am_total w rm U.2
  have eq := hs_compare w sign (U := (i,j)) (V := V) (am_closed w mi ru) rv (by
    intro T rt
    obtain ⟨F,rf,ft⟩ := onto T rt
    obtain ⟨a,af⟩ := hs_total w sign ra rf A.2 F.2
    obtain ⟨b,lb,_⟩ := am_total w (ad_axis w la.1) a
    exact ⟨b,hs_second w ((law au ft a).mp af) (am_star_rev w lm) mi mj lb,
      (law bv ft b).mp (hs_first w af la.1 la.2 lb)⟩)
  exact ⟨am_move w mi am_refl am_refl eq.1,am_move w mj am_refl am_refl eq.2⟩

#print axioms hs_onto
#print axioms hs_mirror_onto
#print axioms hs_image_axis
#print axioms hs_compare
#print axioms hs_add_right
#print axioms hs_force_sum
#print axioms hs_force_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

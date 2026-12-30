import AbcLayerForce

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- Only products surviving every inner degree enter this
    comparison. The exponent is fixed before the scale K. -/
def AbcLayerSmall (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ E, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧
    ∀ d K, IntrinsicSum Q e e d → rc_count Q e o K → (¬ SameRow Q K o) →
      ∃ V h Z, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ AbcRayScale Q e o d K V h ∧
        rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
        ∀ Y B H, rc_count Q e o Y → Smaller Q e o Z Y → rpow_at Q e o Y E H →
          rc_count Q e o B → (¬ SameRow Q B o) →
          (∀ a, rc_count Q e o a → CountDvd Q e o a B → CongruentCount Q e o V a e) →
          AbcLayerSequence Q e o d h Y B → Within Q e o B H

/-- The first stage r=1 already reads the entire B at Y². -/
theorem abc_layer_small (w : rw_marked Q e o f M D P)
    (all : AbcUniform Q e o) : AbcLayerSmall Q e o := by
  refine ⟨e,count_one w,am_one_live w,?_⟩
  intro d K two hK nK
  obtain ⟨V,h,_,hh,nh,scale,_⟩ := abc_ray_stop w all d K two hK nK
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,hi⟩ := plus h e
  obtain ⟨j,ih⟩ := plus i h
  obtain ⟨l,ii⟩ := plus i i
  have hi' := rc_succ hh hi
  have hj := count_add w hi' hh ih
  have nj := abc_add_live w hi' hh (roc_live w hh hi) ih
  obtain ⟨x,Z,hx,xx,fixed⟩ := (abc_first_fixed w hj).mp ((abc_column_identify w).mp all j hj nj)
  have hZ := count_mul w hx hx xx
  have nx := (fixed Z hZ (abc_within_self w Z)).2.1
  refine ⟨V,h,Z,hh,nh,scale,hZ,aq_live w xx nx nx,?_⟩
  intro Y B H hY ZY YH hB nB _ seq
  obtain ⟨W,hW,YY⟩ := cd_mul w hY hY
  have oY := rpow_one w (cd_axis w hY)
  have read := seq o e d i j l l W B
    (rpow_null (cd_axis w (rc_succ (count_one w) two)) am_refl am_refl)
    two hi hj (abc_fan_next w hi ih ii) ((ri_double w two).mpr ii) (abc_within_self w l)
    (rpow_add w oY oY two YY) (rpow_one w (cd_axis w hB))
  obtain ⟨q,hq,_,Zq⟩ := ZY
  have zy : Within Q e o Z Y := ⟨q,hq,Zq⟩
  have first := fixed W hW (within_trans w zy (count_square_bound w hY YY))
  have bx := (abc_layer_read w hj hW first hB nB).mpr read
  exact within_trans w (divisor_within w hB nx bx) (within_trans w (count_square_bound w hx xx)
    ⟨q,hq,(ag_rows w am_refl am_refl (rpow_unique w oY YH)).mp Zq⟩)

theorem abc_layer_uniform (w : rw_marked Q e o f M D P)
    (small : AbcLayerSmall Q e o) : AbcUniform Q e o := by
  obtain ⟨E,hE,_,test⟩ := small
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨_,_,_,_,_,_,_,_,force⟩ := abc_layer_force w d E two hE
  apply abc_tail_uniform w
  intro k hk nk
  obtain ⟨_,K,_,_,hK,nK,send⟩ := force k hk nk
  obtain ⟨V,h,Z,hh,_,scale,hZ,nZ,check⟩ := test d K two hK nK
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r l x y point kl ck rl yx
  have pick := (abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩
  obtain ⟨Y,B,H,hY,cY,YH,hB,nB,HB,good,seq⟩ := send V h hh scale c pick
  exact within_trans w cY ((abc_order w hY hZ).resolve_right
    (fun ZY => read_no_back w HB (check Y B H hY ZY YH hB nB good seq)))

#print axioms AbcLayerSmall
#print axioms abc_layer_small
#print axioms abc_layer_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

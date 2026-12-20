import AbcDigits
import AbcFourth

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

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- Expand the same factors used in both products. For base B,
    u and v accumulate j*h and h respectively, where h is the
    position of the leading digit in slot j. -/
def AbcLayout (Q : X → X → Prop) (e o B l n s u v : X) : Prop :=
  ∀ F : X → X → X → X → X → Prop,
    (∀ j a b, SameRow Q j o → SameRow Q a e → SameRow Q b e → F j a b o o) →
    (∀ j k a b c d g p h t x y z r, F j a b x y → IntrinsicSum Q j e k →
      rc_count Q e o g → (¬ SameRow Q g o) → rpow_at Q e o g k p →
      am_mul Q e o p a c → am_mul Q e o g b d → AbcDigits Q e o B g h →
      am_mul Q e o h k t → IntrinsicSum Q x t z → IntrinsicSum Q y h r → F k c d z r) →
    F l n s u v

theorem abc_layout_groups (layout : AbcLayout Q e o B l n s u v) :
    AbcGroups Q e o l n s := by
  intro F start step
  exact layout (fun j a b _ _ => F j a b) start
    (fun j k a b c d g p _ _ _ _ _ _ old jk hg ng gp pa gb _ _ _ _ =>
      step j k a b c d g p old jk hg ng gp pa gb)

theorem abc_layout_exists (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B) (gs : AbcGroups Q e o l n s) :
    ∃ u v, AbcLayout Q e o B l n s u v := by
  refine gs (fun j a b => ∃ x y, AbcLayout Q e o B j a b x y) ?_ ?_
  · exact fun j a b jo ae be => ⟨o,o,fun _ start _ => start j a b jo ae be⟩
  rintro j k a b c d g p ⟨x,y,old⟩ jk hg ng gp pa gb
  obtain ⟨h,dig⟩ := abc_digits_exists w hB eB hg ng
  obtain ⟨t,_,hk⟩ := cd_mul w (abc_digits_range w hB eB dig).1 (rpow_count gp)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,xt⟩ := plus x t
  obtain ⟨r,yh⟩ := plus y h
  exact ⟨z,r,fun F start step => step j k a b c d g p h t x y z r
    (old F start step) jk hg ng gp pa gb dig hk xt yh⟩

def AbcFloorPower (Q : X → X → Prop) (e o B n i : X) : Prop :=
  rc_count Q e o n ∧ ∃ x, rpow_at Q e o B i x ∧ Within Q e o x n

/-- The upper exponent counts the leading digit in each slot too. -/
def AbcDigitProduct (Q : X → X → Prop) (e o B n i j : X) : Prop :=
  AbcFloorPower Q e o B n i ∧ ∃ k y, IntrinsicSum Q i j k ∧ rpow_at Q e o B k y ∧ Within Q e o n y

theorem abc_floor_mul (w : rw_marked Q e o f M D P) (hB : rc_count Q e o B)
    (ai : AbcFloorPower Q e o B a i) (bj : AbcFloorPower Q e o B b j)
    (ab : am_mul Q e o a b c) (ij : IntrinsicSum Q i j k) :
    AbcFloorPower Q e o B c k := by
  obtain ⟨ha,x,bx,xa⟩ := ai
  obtain ⟨hb,y,by',yb⟩ := bj
  have hx := abc_power_count w hB bx
  obtain ⟨z,_,xy⟩ := cd_mul w hx (abc_power_count w hB by')
  exact ⟨count_mul w ha hb ab,z,rpow_add w bx by' ij xy,abc_mul_mono w hx hb xa yb xy ab⟩

theorem abc_digit_product_mul (w : rw_marked Q e o f M D P) (hB : rc_count Q e o B)
    (ai : AbcDigitProduct Q e o B a i r) (bj : AbcDigitProduct Q e o B b j s)
    (ab : am_mul Q e o a b c) (ij : IntrinsicSum Q i j k) (rs : IntrinsicSum Q r s t) :
    AbcDigitProduct Q e o B c k t := by
  obtain ⟨lo,u,x,ir,bx,ax⟩ := ai
  obtain ⟨low,v,y,js,by',by''⟩ := bj
  have hy := abc_power_count w hB by'
  obtain ⟨z,_,xy⟩ := cd_mul w (abc_power_count w hB bx) hy
  obtain ⟨p,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨abc_floor_mul w hB lo low ab ij,p,z,raq_medial w ir js ij rs uv,
    rpow_add w bx by' uv xy,abc_mul_mono w lo.1 hy ax by'' ab xy⟩

theorem abc_layout_bounds (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (layout : AbcLayout Q e o B l n s u v) :
    AbcFloorPower Q e o B n u ∧ AbcDigitProduct Q e o B s v l := by
  have plus := (an_group w).reversible.toProbeSum.total
  have B0 : rpow_at Q e o B o e := rpow_zero (cd_axis w hB)
  refine layout (fun j a b x y => AbcFloorPower Q e o B a x ∧ AbcDigitProduct Q e o B b y j) ?_ ?_
  · intro j a b jo ae be
    have init : ∀ q, SameRow Q q e → AbcFloorPower Q e o B q o := by
      intro q qe
      exact ⟨count_move w (count_one w) (am_rev qe),e,B0,
        o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev qe)⟩
    exact ⟨init a ae,init b be,o,e,(rc_add_zero w jo).mpr am_refl,B0,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr be⟩
  rintro j k a b c d g p h t x y z r ⟨old,prev⟩ jk hg ng gp pa gb dig hk xt yh
  obtain ⟨_,A,C,bA,bc,Ag,⟨m,hm,_,gm⟩⟩ := abc_digits_range w hB eB dig
  have hA := abc_power_count w hB bA
  obtain ⟨U,_,au,_⟩ := rpow_total w (cd_axis w hA) (rpow_count gp)
  have lower : AbcFloorPower Q e o B p t :=
    ⟨abc_power_count w hg gp,U,abc_power_iterate w bA au hk,abc_power_mono w hA hg Ag au gp⟩
  obtain ⟨L,hL⟩ := plus h e
  have factor : AbcDigitProduct Q e o B g h e :=
    ⟨⟨hg,A,bA,Ag⟩,L,C,hL,rpow_succ bA hL bc,m,hm,gm⟩
  exact ⟨abc_floor_mul w hB lower old pa (an_swap w xt),
    abc_digit_product_mul w hB factor prev gb (an_swap w yh) (an_swap w jk)⟩

#print axioms AbcLayout
#print axioms abc_layout_groups
#print axioms abc_layout_exists
#print axioms AbcFloorPower
#print axioms AbcDigitProduct
#print axioms abc_floor_mul
#print axioms abc_digit_product_mul
#print axioms abc_layout_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import AbcPatternBound
import AbcPositions
import AbcTop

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

/-- At least one summand reaches the power immediately before the
    lower endpoint of the scale. -/
theorem abc_scale_sum (w : rw_marked Q e o f M D P)
    (eB : Smaller Q e o e B)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (sum : IntrinsicSum Q a b c)
    (hx : rc_count Q e o x) (bx : am_mul Q e o B x y) (yc : Within Q e o y c) :
    Within Q e o x a ∨ Within Q e o x b := by
  rcases abc_order w hx ha with xa|ax
  · exact .inl xa
  refine .inr ((abc_order w hx hb).resolve_right ?_)
  rintro ⟨j,hj,_,bj⟩
  obtain ⟨i,hi,ni,ai⟩ := ax
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,xx⟩ := plus x x
  obtain ⟨r,ij⟩ := plus i j
  have nr := fun ro => ni (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hj)
    ((ag_rows w am_refl am_refl ro).mp ij)).1
  have cz : Smaller Q e o c z := ⟨r,count_add w hi hj ij,nr,raq_medial w ai bj sum ij xx⟩
  obtain ⟨g,hg,ng,eg⟩ := eB
  obtain ⟨p,hp,pe⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨t,ee⟩ := plus e e
  have tp := an_swap w (az_rotate w pe ee (an_swap w eg))
  obtain ⟨u,hu,px⟩ := cd_mul w hp hx
  obtain ⟨v,_,tx⟩ := cd_mul w (rc_succ (count_one w) ee) hx
  have zv := (an_group w).single xx (ad_right w (an_group w) ee am_one_left am_one_left tx)
  have zy : Within Q e o z y := ⟨u,hu,(ag_rows w (am_rev zv) am_refl am_refl).mp
    (ad_right w (an_group w) tp tx px bx)⟩
  exact read_no_back w cz (within_trans w zy yc)

/-- A necessary test using only the three codes and the indices.
    No base, factors, digits or height occur in this test. -/
def AbcWide (Q : X → X → Prop) (e o k l A C E : X) : Prop :=
  ∃ d j t U V W x y z p q r, IntrinsicSum Q k e d ∧ IntrinsicSum Q d e j ∧
    AbcTriangle Q e o l t ∧ AbcPositions Q e o k l A U x ∧
    AbcPositions Q e o k l C V y ∧ AbcPositions Q e o k l E W z ∧
    Within Q e o U j ∧ Within Q e o V j ∧ Within Q e o W j ∧
    IntrinsicSum Q U t p ∧ IntrinsicSum Q V t q ∧ IntrinsicSum Q W t r ∧
    Smaller Q e o d r ∧ (Smaller Q e o k p ∨ Smaller Q e o k q)

theorem abc_pattern_wide (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hit : AbcPatternHeight Q e o k l A C E c) : AbcWide Q e o k l A C E := by
  obtain ⟨a,b,ha,hb,_,_,_,sum,d,j,B,_,_,_,_,_,U,V,W,x,y,z,_,_,_,kd,dj,
    ⟨hB,eB,i,_,bi,_,ic,_⟩,_,_,ai,bm,cn,uj,vj,wj,_⟩ := hit
  have topA := abc_layout_top w hB eB (abc_encoded_layout ai)
  have topB := abc_layout_top w hB eB (abc_encoded_layout bm)
  have topC := abc_layout_top w hB eB (abc_encoded_layout cn)
  obtain ⟨t,r,_,tri,wr,_⟩ := topC
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,up⟩ := plus U t
  obtain ⟨q,vq⟩ := plus V t
  have dr := abc_top_strict w hB eB (roc_live w hk kd) bi ic
    (abc_layout_top w hB eB (abc_encoded_layout cn)) tri wr
  refine ⟨d,j,t,U,V,W,x,y,z,p,q,r,kd,dj,tri,abc_encoded_positions ai,
    abc_encoded_positions bm,abc_encoded_positions cn,uj,vj,wj,up,vq,wr,dr,?_⟩
  obtain ⟨s,_,bs,_⟩ := rpow_total w (cd_axis w hB) hk
  rcases abc_scale_sum w eB ha hb sum (abc_power_count w hB bs) ((rpow_step w bs kd).mp bi) ic with
    sa|sb
  · exact .inl (abc_top_strict w hB eB nk bs sa topA tri up)
  exact .inr (abc_top_strict w hB eB nk bs sb topB tri vq)

#print axioms abc_scale_sum
#print axioms AbcWide
#print axioms abc_pattern_wide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

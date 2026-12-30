import BPyReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A zero of the actual layer at p fixes its square entry. The
    missing amount in its magnitude is at most the depth squared. -/
theorem bmd_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p q) (ii : am_mul Q e o i i J)
    (hc : rc_count Q e o c) (ch : IntrinsicSum Q c J p) (blank : G p x) (xo : SameRow Q x o) :
    ∃ b, BSmSize Q e o G q b ∧ Within Q e o c b := by
  have src := bu_reading w hA hB mask
  obtain ⟨hi,data⟩ := bo_layer w src.1 path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := bk_unit w unit path
  obtain ⟨_,⟨r,_,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨l,hl,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨g,pg⟩ := src.1.1 p hp.1 hp.2.1
  obtain ⟨a,ra⟩ := src.1.1 r hr.1 hr.2.1
  obtain ⟨u,ru⟩ := data.1 r hr.1 hr.2.1
  obtain ⟨z,lz⟩ := data.1 l hl (aq_live w rr hr.2.1 hr.2.1)
  obtain ⟨y,qy⟩ := data.1 q (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
  have ao := (src.2.1 r hr).2 cut r a (cd_self w hr.1) ra
  have iu := (rc_add_zero w ao).mp (an_swap w (bo_prime w src.1 unit path hr ra ru))
  obtain ⟨_,_,_,v,iv,s,hs,zs⟩ :=
    bpy_column w hA hB mask hr cut path (rpow_one w (cd_axis w hr.1)) rr ru lz
  have zj := (ag_rows w am_refl am_refl (am_congr w iv ii am_refl (am_rev iu))).mp zs
  have grp := an_group w
  obtain ⟨b,sc⟩ := grp.reversible.toProbeSum.total s c
  have zb := az_rotate w zj sc (an_swap w ch)
  obtain ⟨t,m,n,pe,go,yt,zn⟩ := bpy_full w hA hB mask hp keep pg hr cut pp rr path
    (rpow_zero (cd_axis w hp.1)) (rpow_zero (cd_axis w hr.1))
    (am_one_right w (cd_axis w (count_mul w hp.1 hp.1 pp)))
    (am_one_right w (cd_axis w hl)) (am_one_right w (cd_axis w hp.1)) one blank qy lz
  have tp := am_congr w pe (am_one_right w (cd_axis w hp.1)) am_refl am_refl
  have nz := am_rev ((rc_add_zero w ((am_zero w go).mpr (.inr xo))).mp zn)
  have py := (ag_rows w tp am_refl nz).mp (an_swap w yt)
  have yb := az_difference w py (grp.reversible.toProbeSum.zero (ra_origin w) z).2 zb
  exact ⟨b,⟨count_add w hs hc sc,y,qy,.inr (an_swap w yb)⟩,s,hs,an_swap w sc⟩

/-- Use exactly one of the first two prime powers. Its cleared
    magnitude divided by its index is at least (p-i²)/p². -/
theorem bmd_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p q) (ii : am_mul Q e o i i J)
    (hc : rc_count Q e o c) (ch : IntrinsicSum Q c J p) :
    ∃ k d b m n, rpow_at Q e o p k d ∧ CountDvd Q e o p d ∧ Within Q e o d q ∧
      BSmSize Q e o G d b ∧ am_mul Q e o c d m ∧ am_mul Q e o q b n ∧ Within Q e o m n := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨b,hb,x,px,bx⟩ := (bmag_size_data w data).1 p hp.1 hp.2.1
  have hq := count_mul w hp.1 hp.1 pp
  have pow := rpow_one w (cd_axis w hp.1)
  rcases hs_row_cases w x o with xo|nx
  · obtain ⟨a,qa,ca⟩ := bmd_square w hA hB mask path hp keep pp ii hc ch px xo
    obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
    obtain ⟨m,_,cq⟩ := cd_mul w hc hq
    obtain ⟨n,_,qa'⟩ := cd_mul w hq qa.1
    exact ⟨r,q,a,m,n,rpow_succ pow two pp,⟨p,hp.1,pp⟩,bo_inside w,qa,cq,qa',
      be_mono w hq ca (aq_comm w cq (cd_axis w hq)) qa'⟩
  have eb := bmag_lower w data hp.1 hp.2.1 (count_one w) px nx
    ⟨x,data.2.1 p x hp.1 hp.2.1 px,am_one_left⟩ ⟨hb,x,px,bx⟩
  obtain ⟨m,_,cp⟩ := cd_mul w hc hp.1
  obtain ⟨n,_,qb⟩ := cd_mul w hq hb
  have mq := be_mono w hp.1 ⟨J,count_mul w hi hi ii,ch⟩ (aq_comm w cp (cd_axis w hp.1)) pp
  exact ⟨e,p,b,m,n,pow,cd_self w hp.1,count_square_bound w hp.1 pp,⟨hb,x,px,bx⟩,cp,qb,
    within_trans w mq (be_mono w hq eb (am_one_right w (cd_axis w hq)) qb)⟩

#print axioms bmd_square
#print axioms bmd_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

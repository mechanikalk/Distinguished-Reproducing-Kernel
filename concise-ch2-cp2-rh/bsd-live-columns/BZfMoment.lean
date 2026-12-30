import BZeModel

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

/-- The simultaneous weight conditions occur strictly after a prime
    outside any prescribed exclusion. The first multiple contributes
    throughout the gap for every row with unit initial reading. -/
theorem bzf_moment (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (hb : rc_count Q e o b) :
    ∃ n p, BZcMoment Q e o m r n G ∧ Within Q e o b n ∧ CountPrime Q e o p ∧
      ¬ CountDvd Q e o p g ∧ Smaller Q e o p n ∧
      ∀ H, BOData Q e o H → H e e → ∀ y, BKAt Q e o H n p y → ¬ SameRow Q y o := by
  obtain ⟨t,c,ht,nt,hc,hit⟩ := bzc_moment w hA hB mask path nh hr nr hm nm
  obtain ⟨p,_,hp,_,miss,tp,⟨x,hx,_,bx⟩,⟨y,hy,_,cy⟩⟩ :=
    bv_witness w (bv_join w (bv_keep hg ng) (bv_join w (bce_after w ht)
      (bv_join w (bce_after w hb) (bce_after w hc))))
  obtain ⟨u,hu,ue⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨q,d,j,z,hq,tq,dj,hj,hz,jz,nz⟩ := count_remainder w hu ht nt
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,qe⟩ := plus q e
  have hl := rc_succ hq qe
  obtain ⟨v,hv,tl⟩ := cd_mul w ht hl
  obtain ⟨n,ve⟩ := plus v e
  have dt := ag_distrib w qe tq (am_one_right w (cd_axis w ht)) tl
  have uz := defect_assoc w dj jz dt
  have pz := an_swap w (az_rotate w (an_swap w uz) ue ve)
  have pn : Within Q e o p n := ⟨z,hz,pz⟩
  have zp := bh_then w ⟨j,hj,an_swap w jz⟩ tp
  have con := residue_symm (residue_add_multiple w (count_one w) ht nt hl tl (an_swap w ve))
  refine ⟨n,p,hit n (rc_succ hv ve) (roc_live w hv ve) (within_trans w ⟨y,hy,cy⟩ pn) con,
    within_trans w ⟨x,hx,bx⟩ pn,hp,miss,⟨z,hz,nz,pz⟩,?_⟩
  intro H data unit a atN
  exact roc_live w hz (bk_single w data unit hp.1 hp.2.1 hz zp pz atN)

#print axioms bzf_moment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

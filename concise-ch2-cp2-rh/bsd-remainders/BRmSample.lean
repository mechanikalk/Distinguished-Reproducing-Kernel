import BRmShort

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

/-- Keep the additional bound pm ≤ r(m+1) in the prime sample. -/
theorem brm_sample (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hm : rc_count Q e o m) (ma : IntrinsicSum Q m e a) :
    ∃ r z p n v, rc_count Q e o r ∧ Within Q e o b r ∧ am_mul Q e o r r z ∧
      CountPrime Q e o p ∧ ¬ Within Q e o p r ∧ am_mul Q e o p m n ∧ Within Q e o n z ∧
      am_mul Q e o r a v ∧ Within Q e o n v := by
  have ha := rc_succ hm ma
  obtain ⟨l,hl,both⟩ := bb_middle_after w hb ha
  obtain ⟨r,z,p,hr,lr,rr,hp,rp,_⟩ := bsm_room w hl
  obtain ⟨br,ar,_⟩ := both r lr
  obtain ⟨n,_,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨u,_,rm⟩ := cd_mul w hr hm
  obtain ⟨v,_,ra⟩ := cd_mul w hr ha
  have mr := within_trans w ⟨e,count_one w,ma⟩ ar
  have nv := bds_harmonic_add w (bo_inside w) mr
    (ad_right w (an_group w) rp rm am_one_left pm)
    (ag_distrib w ma rm (am_one_right w (cd_axis w hr)) ra)
  exact ⟨r,z,p,n,v,hr,br,rr,hp,read_no_back w ⟨e,count_one w,am_one_live w,rp⟩,
    pm,within_trans w nv (be_mono w hr ar ra rr),ra,nv⟩

/-- Before the first possible prime the entire filtered scan vanishes. -/
theorem brm_blank (w : rw_marked Q e o f M D P)
    (nr : Within Q e o n r) (read : BOScan Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n) o n x) :
    SameRow Q x o := by
  refine bk_zero w (F := fun _ y => SameRow Q y o) (fun _ _ _ _ h => h)
    (bqr_scan w ?_ read)
  rintro d y _ _ dn ⟨b,c,db,_,bc⟩
  exact (am_zero w bc).mpr (.inl (db.resolve_left
    (fun hit => hit.1.2 (within_trans w dn nr))).2)

#print axioms brm_sample
#print axioms brm_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

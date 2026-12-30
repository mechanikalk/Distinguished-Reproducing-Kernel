import BQrCover
import BQrGate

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

/-- Some window (r,r²] past any prescribed start contains a fresh
    prime. Choose the prime first and then its predecessor. -/
theorem bqr_room (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ r z p, rc_count Q e o r ∧ Within Q e o b r ∧ am_mul Q e o r r z ∧
      CountPrime Q e o p ∧ ¬ Within Q e o p r ∧ Within Q e o p z := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  obtain ⟨a,ha,both⟩ := bb_middle_after w hb hd
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w ha
  obtain ⟨p,_,hp,_,miss⟩ := bv_witness w (bv_keep ht nt)
  have pa : ¬ Within Q e o p a := fun hit => miss (cover p hp.1 hp.2.1 hit)
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ar : Within Q e o a r := by
    obtain ⟨j,hj,aj|pj⟩ := rc_distance w ha hp.1
    · exact bqh_back w rp ⟨j,hj,aj⟩
        (fun ap => pa ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ap)⟩)
    exact (pa ⟨j,hj,pj⟩).elim
  obtain ⟨br,dr,_⟩ := both r ar
  obtain ⟨z,_,rr⟩ := cd_mul w hr hr
  obtain ⟨s,_,rd⟩ := cd_mul w hr hd
  have er := within_trans w (show Within Q e o e d from ⟨e,count_one w,two⟩) dr
  have ps := bds_harmonic_add w (bo_inside (x:=r) w) er rp
    (ag_distrib w two (am_one_right w (cd_axis w hr)) (am_one_right w (cd_axis w hr)) rd)
  exact ⟨r,z,p,hr,br,rr,hp,fun pr => read_no_back w ⟨e,count_one w,am_one_live w,rp⟩ pr,
    within_trans w ps (be_mono w hr dr rd rr)⟩

/-- Passing a fixed finite exception is automatic for all outer
    spacings in a sufficiently late window. -/
theorem bqr_miss (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (br : Within Q e o b r)
    (cover : BACovers Q e o r t) (hp : CountPrime Q e o p)
    (hit : BQrOuter Q e o t p) : ¬ CountDvd Q e o p b :=
  fun pb => hit.1 p hp (cd_self w hp.1) (cd_trans w pb (cover b hb nb br))

#print axioms bqr_room
#print axioms bqr_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

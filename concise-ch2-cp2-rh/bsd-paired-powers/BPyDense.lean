import BPyBand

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

/-- A positive reading at every surviving index already precludes a
    thin double total. The x positions t i + 1 for 1 ≤ i ≤ x survive
    and fit in the first scan through (t + 1) x. -/
theorem bpy_dense (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (positive : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → BSpAvoid Q e o t n →
      G n x → rc_count Q e o x ∧ ¬ SameRow Q x o) :
    ¬ BOThin Q e o (BSpRough Q e o t G) := by
  intro thin
  have out := bsp_rough_data w data ht nt
  have pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BSpRough Q e o t G n x → rc_count Q e o x := by
    rintro n x hn nn (⟨_,xo⟩|⟨keep,gx⟩)
    · exact rc_null xo
    exact (positive n x hn nn keep gx).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ts⟩ := plus t e
  have hs := rc_succ ht ts
  have ns := roc_live w ht ts
  obtain ⟨k,sk⟩ := plus s e
  have hk := rc_succ hs sk
  obtain ⟨c,hc,late⟩ := bmag_flat w out pos thin k hk
  obtain ⟨x,cx⟩ := plus c e
  have hx := rc_succ hc cx
  have nx := roc_live w hc cx
  obtain ⟨m,hm,sx⟩ := cd_mul w hs hx
  have xs := aq_comm w sx (cd_axis w hx)
  have xm := divisor_within w hx (aq_live w sx ns nx) ⟨s,hs,xs⟩
  obtain ⟨u,dst⟩ := bo_exists w out (rc_null am_refl) hm
  obtain ⟨_,src⟩ := bo_exists w (ba_ones w) (rc_null am_refl) hx
  let R := fun i j => ∃ b, am_mul Q e o t i b ∧ IntrinsicSum Q b e j
  have xu : Within Q e o x u := by
    refine bmag_pack w (R := R) (ba_ones w) out pos
      (ba_fold_move w src (ba_triangle_scan w src)) dst ?_ ?_
    · intro i a hi ni ix ae
      obtain ⟨b,hb,ti⟩ := cd_mul w ht hi
      obtain ⟨j,bj⟩ := plus b e
      have hj := rc_succ hb bj
      have nj := roc_live w hb bj
      have avoid : BSpAvoid Q e o t j := by
        intro p hp pj pt
        exact bp_odd_one w hp (bhc_signed
          (cd_diff w hp.1 (count_one w) (cd_trans w pt ⟨i,hi,ti⟩) pj bj))
      obtain ⟨z,_,si⟩ := cd_mul w hs hi
      have bi := ag_distrib w ts (aq_comm w ti (cd_axis w hi))
        (am_one_right w (cd_axis w hi)) (aq_comm w si (cd_axis w hi))
      have jz := bds_harmonic_add w (bo_inside w)
        (divisor_within w (count_one w) ni ⟨i,hi,am_one_left⟩) bj bi
      refine ⟨j,hj,nj,within_trans w jz (be_mono w hs ix si sx),⟨b,ti,bj⟩,?_⟩
      intro v hit
      obtain ⟨hv,nv⟩ := positive j v hj nj avoid (hit.resolve_left (fun no => no.1 avoid)).2
      obtain ⟨d,hd,ed⟩ := divisor_within w (count_one w) nv ⟨v,hv,am_one_left⟩
      exact ⟨d,hd,(ag_rows w (am_rev ae) am_refl am_refl).mp ed⟩
    rintro i j a b ⟨_,ti,ca⟩ ⟨_,tj,db⟩ ab
    exact (am_cancel w nt ti tj).mpr (rc_injective w ca db ab)
  have hu := (bsz_flat_mono w out pos hm hm (bo_inside w) dst dst).1
  obtain ⟨v,_,ku⟩ := cd_mul w hk hu
  obtain ⟨z,_,kx⟩ := cd_mul w hk hx
  have cm := within_trans w ⟨e,count_one w,cx⟩ xm
  have zm := within_trans w (be_mono w hk xu kx ku) (late m u v hm cm dst ku)
  exact read_no_back w ⟨e,count_one w,am_one_live w,sk⟩
    (be_order w hx nx hk hs (aq_comm w kx (cd_axis w hx)) xs zm)

#print axioms bpy_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

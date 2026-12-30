import BCrSmall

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

/-- The first sum at n is the difference of the adjacent double totals.
    Use the same magnification 2m at both ends of the step. -/
theorem bcr_start (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (thin : BOThin Q e o G) : BCrSmall Q e o G := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨b,hb,late⟩ := thin j hj (aq_live w pm (ri_two_live w two) nm)
  obtain ⟨c,bc⟩ := plus b e
  obtain ⟨d,hd,after⟩ := bb_middle_after w hb (rc_succ hb bc)
  refine ⟨d,hd,?_⟩
  intro n u v r hn nn dn scan mu sq
  obtain ⟨bn,cn,ne⟩ := after n dn
  obtain ⟨a,ha,an⟩ := (rc_cases hn).resolve_left nn
  have na : ¬ SameRow Q a o :=
    fun ao => ne (am_rev ((rc_add_zero w ao).mp (an_swap w an)))
  obtain ⟨x,prev⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) ha
  obtain ⟨y,xu⟩ := plus x u
  have now : BOTotal Q e o G n y :=
    bo_next ha prev an (.inl ⟨cd_zero w hn am_refl,u,scan,xu⟩)
  obtain ⟨s,_,aa⟩ := cd_mul w ha ha
  obtain ⟨l,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨k,jy,_⟩ := am_total w (cd_axis w hj) y
  obtain ⟨z,ju,_⟩ := am_total w (cd_axis w hj) u
  have left := be_extent w (be_both w ha hn ⟨e,count_one w,an⟩ aa sq)
    (late a x l s ha na (be_skip w bc an cn) prev jx aa)
  have right := late n y k r hn nn bn now jy sq
  exact bb_middle_half w two hm pm (bo_signed w data scan) (count_mul w hn hn sq)
    mu ju (fun _ rr => bq_box_diff w right left (ag_distrib w (an_swap w xu) ju jx jy) rr)

/-- Bound the magnified first sum at every endpoint through b,
    including the empty scan. -/
theorem bcr_finite (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧ ∀ n u v, rc_count Q e o n → Within Q e o n b →
      BOScan Q e o G o n u → am_mul Q e o m u v → Box Q e o v c := by
  obtain ⟨l,hl,early⟩ := bds_finite w (bo_sum_data w data) hb
  obtain ⟨c,hc,ml⟩ := cd_mul w hm hl
  refine ⟨c,hc,?_⟩
  intro n u v hn nb scan mu
  rcases hs_row_cases w n o with no|nn
  · exact ⟨o,rc_null am_refl,⟨c,hc,((an_group w).reversible.toProbeSum.zero (ra_origin w) c).1⟩,
      .inl ((am_zero w mu).mpr (.inr (bk_empty w no scan)))⟩
  exact bq_box_mul w (be_self w hm) (early n u hn nn nb scan) mu ml

#print axioms bcr_start
#print axioms bcr_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BKInterpStep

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The weights and both endpoints come from the stride and the two
    running sums. No sign condition on the original readings is needed. -/
theorem bk_interpolate (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hn : rc_count Q e o n)
    (atN : BKAt Q e o F n m v) : BKInterp Q e o F n m v := by
  refine atN (fun a b => rc_count Q e o a → BKInterp Q e o F a m b) ?_ ?_ hn
  · intro a b ao bo _
    obtain ⟨s,hs,sm⟩ := (rc_cases hm).resolve_left nm
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact ⟨o,o,o,s,e,o,o,o,o,o,rc_null am_refl,.inl ⟨am_refl,am_refl⟩,
      ⟨rc_null am_refl,rc_null am_refl,⟨m,hm,nm,(zero m).1⟩,o,
        am_zero_right w (cd_axis w hm),(rc_add_zero w am_refl).mpr (am_rev ao)⟩,
      (zero e).1,hs,sm,bo_start am_refl am_refl,bo_start am_refl am_refl,
      bo_start am_refl am_refl,bo_start ao am_refl,(zero o).1,
      am_zero_right w (cd_axis w hs),am_one_left,(rc_add_zero w am_refl).mpr (am_rev bo)⟩
  intro a b i j ha ih ab step hb
  obtain ⟨_,x,atX,ix⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hb am_refl))
  refine bk_interp_step w data hm nm ha (ih ha) ab ?_
  intro y atY
  have xy := (bo_sum_data w (bk_stride w data hm nm)).2.2 b b x y hb
    (roc_live w ha ab) am_refl atX atY
  exact (ag_rows w am_refl xy am_refl).mp ix

/-- Both original endpoints lie within the tested range. The interpolation
    therefore preserves nonnegativity through every positive stride. -/
theorem bk_up (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hn : rc_count Q e o n)
    (up : BKUp Q e o F n) (atN : BKAt Q e o F n m v) : rc_count Q e o v := by
  obtain ⟨i,q,r,s,t,A,B,a,b,_,hi,iq,⟨hq,hr,_,d,mq,dr⟩,re,hs,_,old,cur,
    _,_,_,sa,tb,ab⟩ := bk_interpolate w data hm nm hn atN
  obtain ⟨j,hj,jm⟩ := (rc_cases hm).resolve_left nm
  obtain ⟨p,hp,jq⟩ := cd_mul w hj hq
  have qd : Within Q e o q d :=
    ⟨p,hp,an_swap w (ad_right w (an_group w) jm jq am_one_left mq)⟩
  have qn : Within Q e o q n := within_trans w qd ⟨r,hr,dr⟩
  have bound : Within Q e o i q := by
    rcases iq with ⟨io,qo⟩|ie
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev qo))⟩
    exact ⟨e,count_one w,ie⟩
  have hA := up i A hi (within_trans w bound qn) old
  have hB := up q B hq qn cur
  exact count_add w (count_mul w hs hA sa) (count_mul w (rc_succ hr re) hB tb) ab

#print axioms bk_interpolate
#print axioms bk_up
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

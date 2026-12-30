import BCvBase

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

/-- At n = pm the recurrence compares the coefficient at n with the
    product of the readings at p and m. The correction is bounded by
    m, including the case in which there is no second prime step. -/
theorem bcv_gain_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) (nn : ¬ SameRow Q n o)
    (hv : rc_count Q e o v)
    (saving : ∀ a z, BUCoeff Q e o A B h p a → am_mul Q e o v a z → Box Q e o z l)
    (fx : BUCoeff Q e o A B h n x)
    (vx : am_mul Q e o v x y) (lv : IntrinsicSum Q l v s)
    (sm : am_mul Q e o s m b) : Box Q e o y b := by
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have nm := fun mo => nn ((am_zero w pm).mpr (.inr mo))
  obtain ⟨a,fp⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨c,fc⟩ := data.1 m hm nm
  obtain ⟨z,fz⟩ := (bk_stride w data hp.1 hp.2.1).1 m hm nm
  obtain ⟨i,j,pz,ac,xi⟩ := be_column_multiple w law hp keep fp hm pm fx fc fz
  have back : Box Q e o i m := by
    rcases fz with ⟨d,hd,pd,fd⟩|⟨_,zo⟩
    · have nd := fun do' => nm ((am_zero w pd).mpr (.inr do'))
      exact bq_box_mul w (be_self w hp.1) (bgr_initial w hA hB hh hd nd fd) pz pd
    exact ⟨o,rc_null am_refl,⟨m,hm,((an_group w).reversible.toProbeSum.zero
      (ra_origin w) m).1⟩,.inl ((am_zero w pz).mpr (.inr zo))⟩
  have rv := cd_axis w hv
  obtain ⟨q,va,_⟩ := am_total w rv a
  obtain ⟨_,vi,_⟩ := am_total w rv i
  obtain ⟨_,vj,_⟩ := am_total w rv j
  obtain ⟨_,lm,_⟩ := am_total w (az_diff_axis w rv (ad_axis w sm) (an_swap w lv)) m
  obtain ⟨_,_,vm⟩ := cd_mul w hv hm
  have top := bq_box_mul w (saving a q fp va) (bgr_initial w hA hB hh hm nm fc)
    (am_compose w va ac vj) lm
  exact bq_box_diff w top (bq_box_mul w (be_self w hv) back vi vm)
    (ag_distrib w xi vx vi vj) (ad_right w (an_group w) lv lm vm sm)

#print axioms bcv_gain_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

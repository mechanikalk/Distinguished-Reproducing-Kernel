import BYbReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G H I : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z A B h g g' N : X}

/-- A newly omitted column and the original masked column at two
    start with equal readings. Their successive scans stay equal,
    so the same depth bound holds at every power of the new prime. -/
theorem byc_upper_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hg : rc_count Q e o g) (hp : CountPrime Q e o p) (prod : am_mul Q e o p g g')
    (next : BORepeat Q e o (BUCoeff Q e o A B g') i H) :
    ∀ k a b x y, rpow_at Q e o p k a → am_mul Q e o p a b → H a x → H b y →
      rc_count Q e o x ∧ rc_count Q e o y ∧ ∃ u, am_mul Q e o i x u ∧ Within Q e o y u := by
  obtain ⟨_,⟨r,_,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have src := bu_reading w hA hB mask
  have law := bu_law w hA hB (count_mul w hp.1 hg prod)
  have out := bu_data w law
  have paired : ∃ I, BORepeat Q e o (BUCoeff Q e o A B h) i I ∧
      BOData Q e o I ∧ I e e ∧ ∀ j c t u v, rpow_at Q e o p j c → rpow_at Q e o r j t →
        H c u → I t v → SameRow Q u v := by
    refine (next (fun j U => BOData Q e o U ∧ U e e ∧
      ∃ I, BORepeat Q e o (BUCoeff Q e o A B h) j I ∧ BOData Q e o I ∧ I e e ∧
        ∀ k c t u v, rpow_at Q e o p k c → rpow_at Q e o r k t →
          U c u → I t v → SameRow Q u v) ?_ ?_).2.2
    · intro _ io
      refine ⟨out,bu_start am_refl am_refl,BUCoeff Q e o A B h,bo_begin io,src.1,
        bu_start am_refl am_refl,?_⟩
      intro j c t u v pc rt cu tv
      rcases rpow_cases pc with ⟨jo,ce⟩|⟨k,a,pa,kj,ac⟩
      · have te := (rpow_zero_iff w (cd_axis w hr.1) jo).mp rt
        have eu := out.2.2 e c e u (count_one w) (am_one_live w) (am_rev ce)
          (bu_start am_refl am_refl) cu
        have ev := src.1.2.2 e t e v (count_one w) (am_one_live w) (am_rev te)
          (bu_start am_refl am_refl) tv
        exact am_trans (am_rev eu) ev
      obtain ⟨b,rb,hb⟩ := bmo_pow w hr.1 (rpow_count pa)
      have uo := bu_omit w law hp ⟨g,hg,prod⟩ ⟨a,bmo_count w hp.1 pa,ac⟩ cu
      have vo := (src.2.1 r hr).2 cut t v ⟨b,hb,(rpow_step w rb kj).mp rt⟩ tv
      exact am_trans uo (am_rev vo)
    rintro _ _ U ⟨data,unit,I,prior,other,one,same⟩ step
    exact ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) unit,
      BODiv Q e o I,bo_more prior step,bo_repeat_data w other,bo_initial w (cd_self w (count_one w)) one,
      bpy_balance_pass w hp hr data other unit one same⟩
  obtain ⟨I,other,data,_,same⟩ := paired
  intro k a b x y pow pa ax by'
  obtain ⟨c,pow',hc⟩ := bmo_pow w hr.1 (rpow_count pow)
  obtain ⟨d,hd,rc⟩ := cd_mul w hr.1 hc
  have nc := bmo_live w hr.2.1 pow'
  obtain ⟨z,cz⟩ := data.1 c hc nc
  obtain ⟨v,dv⟩ := data.1 d hd (aq_live w rc hr.2.1 nc)
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have xz := same k a c x z pow pow' ax cz
  have yv := same j b d y v (rpow_succ pow kj pa) (rpow_succ pow' kj rc) by' dv
  obtain ⟨hz,hv,_,u,iz,l,hl,vl⟩ := bpy_column w hA hB mask hr cut other pow' rc cz dv
  exact ⟨count_move w hz (am_rev xz),count_move w hv (am_rev yv),u,
    am_move w iz am_refl (am_rev xz) am_refl,l,hl,(ag_rows w (am_rev yv) am_refl am_refl).mp vl⟩

#print axioms byc_upper_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

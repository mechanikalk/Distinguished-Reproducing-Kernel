import BOpReturn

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
variable {G R : X → X → Prop}

/-- The two scans advance at the same index. Charge n for every entry
    and a further m n for every unit of the nonnegative count. -/
theorem bcv_small_scan (w : rw_marked Q e o f M D P)
    (linear : ∀ i x, rc_count Q e o i → ¬ SameRow Q i o → G i x → Box Q e o x i)
    (out : BOData Q e o R)
    (pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → R i y → rc_count Q e o y)
    (good : ∀ i x y z, rc_count Q e o i → ¬ SameRow Q i o → G i x → R i y →
      SameRow Q y o → am_mul Q e o m x z → Box Q e o z i)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (mn : am_mul Q e o m n s)
    (lim : Within Q e o i n) (scan : BOScan Q e o G o i x) (cnt : BOScan Q e o R o i y)
    (mx : am_mul Q e o m x z) (ni : am_mul Q e o n i a) (sy : am_mul Q e o s y b)
    (ab : IntrinsicSum Q a b c) : Box Q e o z c := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hs := count_mul w hm hn mn
  have rm := cd_axis w hm
  have rs := cd_axis w hs
  refine scan (fun i x => ∀ y z a b c, Within Q e o i n → BOScan Q e o R o i y →
    am_mul Q e o m x z → am_mul Q e o n i a → am_mul Q e o s y b →
    IntrinsicSum Q a b c → Box Q e o z c) ?_ ?_ y z a b c lim cnt mx ni sy ab
  · intro i x io xo y z a b c _ read mz na sb sum
    have ao := (am_zero w na).mpr (.inr io)
    have bo := (am_zero w sb).mpr (.inr (bk_empty w io read))
    have oc := am_trans (am_rev ao) ((rc_add_zero w bo).mp sum)
    exact ⟨o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr oc⟩,
      .inl ((am_zero w mz).mpr (.inr xo))⟩
  intro i j u v hi prev ij step y z a b c jn read mv nj sy' sum
  have hj := rc_succ hi ij
  have live := roc_live w hi ij
  obtain ⟨_,g,hit,ug⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨l,old⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨r,jr⟩ := out.1 j hj live
  have hr := pos j r hj live jr
  obtain ⟨p,mu,_⟩ := am_total w rm u
  obtain ⟨q,mg,_⟩ := am_total w rm g
  obtain ⟨A,_,na⟩ := cd_mul w hn hi
  obtain ⟨B,sl,_⟩ := am_total w rs l
  obtain ⟨C,AB⟩ := plus A B
  have first := prev l p A B C (within_trans w ⟨e,count_one w,ij⟩ jn) old mu na sl AB
  obtain ⟨t,ht,sr⟩ := cd_mul w hs hr
  obtain ⟨d,nt⟩ := plus n t
  have next : Box Q e o q d := by
    rcases hs_row_cases w r o with ro|nr
    · exact be_extent w (within_trans w jn ⟨t,ht,nt⟩) (good j g r q hj live hit jr ro mg)
    have st := be_mono w hs (be_pos w hr nr) (am_one_right w rs) sr
    exact be_extent w (within_trans w st ⟨n,hn,an_swap w nt⟩)
      (bq_box_mul w (be_self w hm) (be_extent w jn (linear j g hj live hit)) mg mn)
  have Aa := ag_distrib w ij na (am_one_right w (cd_axis w hn)) nj
  have Bb := ag_distrib w (bk_next w out hi ij old jr read) sl sr sy'
  exact be_plus w first next (ag_distrib w ug mu mg mv) (bp_grid w Aa Bb sum AB nt)

/-- A linear entry bound and arbitrarily sparse exceptions to its
    magnified versions force the first running sum below every
    positive fraction of the square. -/
theorem bcv_small (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (linear : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → Box Q e o x n)
    (often : ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ R b, BOData Q e o R ∧ rc_count Q e o b ∧
        (∀ n y, rc_count Q e o n → ¬ SameRow Q n o → R n y → rc_count Q e o y) ∧
        (∀ n u v, rc_count Q e o n → Within Q e o b n → BOScan Q e o R o n u →
          am_mul Q e o m u v → Within Q e o v n) ∧
        ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o → G n x → R n y →
          SameRow Q y o → am_mul Q e o m x z → Box Q e o z n) : BCrSmall Q e o G := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨k,hk,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨R,b,out,hb,pos,sparse,good⟩ := often k hk (aq_live w pm (ri_two_live w two) nm)
  refine ⟨b,hb,?_⟩
  intro n u y z hn _ bn scan mu sq
  obtain ⟨r,read⟩ := bo_exists w out (rc_null am_refl) hn
  obtain ⟨v,kr,_⟩ := am_total w (cd_axis w hk) r
  obtain ⟨x,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨s,hs,kn⟩ := cd_mul w hk hn
  obtain ⟨t,sr,_⟩ := am_total w (cd_axis w hs) r
  obtain ⟨c,zt⟩ := plus z t
  have nv := bhc_assoc w (aq_comm w kn (cd_axis w hn)) kr sr
  have tz := be_mono w hn (sparse n r v hn bn read kr) nv sq
  have box := bcv_small_scan w linear out pos good hk hn kn (bo_inside w) scan read ku sq sr zt
  exact bb_middle_half w two hm pm (bo_signed w data scan) (count_mul w hn hn sq) mu ku
    (fun _ zz => be_extent w (bds_harmonic_add w (bo_inside w) tz zt zz) box)

#print axioms bcv_small_scan
#print axioms bcv_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

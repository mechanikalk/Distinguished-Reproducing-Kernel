import BIcParts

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

/-- Every nonempty product exceeds the unit. -/
theorem bic_nonunit (w : rw_marked Q e o f M D P)
    (prod : BIcProduct Q e o t j u) (nj : ¬ SameRow Q j o) : ¬ SameRow Q u e := by
  refine (prod (fun i a => rc_count Q e o a ∧ (¬ SameRow Q i o → ¬ SameRow Q a e))
    (fun _ io => ⟨count_one w,fun ni => (ni io).elim⟩) ?_).2 nj
  rintro _ _ a p v ⟨ha,_⟩ _ hp _ _ pa
  exact ⟨count_mul w hp.1 ha pa,fun _ ve =>
    hp.2.2.1 (factor_one w hp.1 ha (am_move w pa am_refl am_refl ve)).1⟩

/-- A single precision on the complementary sum gives an all-endpoint
    bound for the full row. Above the finite initial part, the omitted
    intersection consumes at most half the previous radius. -/
theorem bic_hold (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (two : IntrinsicSum Q e e q) (dq : am_mul Q e o d q l)
    (hb : rc_count Q e o b)
    (late : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∃ j u I y, BIcProduct Q e o t j u ∧ Within Q e o l j ∧ Within Q e o u n ∧
        BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i I ∧
        BOTotal Q e o I n y ∧ BEBox Q e o q e n y) :
    ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      ∀ n x, rc_count Q e o n → BOTotal Q e o G n x → BEBox Q e o e r n x := by
  have data := bu_data w (bu_law w hA hB hh)
  have src := (bo_layer w data path).2
  have one := count_one w
  have hq := rc_succ one two
  have nq := ri_two_live w two
  have nl := aq_live w dq nd nq
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,bc⟩ := plus b e
  have hc := rc_succ hb bc
  obtain ⟨a,ha,early⟩ := be_prefix w src one hc
  obtain ⟨r,ar⟩ := plus a e
  have hr := rc_succ ha ar
  have nr := roc_live w ha ar
  obtain ⟨v,_,qr⟩ := cd_mul w hq hr
  refine ⟨r,hr,nr,?_⟩
  intro n x hn read
  refine row_count_descent w (fun n => ∀ x, BOTotal Q e o G n x → BEBox Q e o e r n x) ?_ hn x read
  intro n hn ih x total
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w one hr no total
  obtain ⟨v',hv',nc|cn⟩ := rc_distance w hn hc
  · exact be_more w hn ⟨e,one,ar⟩ (early n x hn nn ⟨v',hv',nc⟩ total)
  obtain ⟨j,u,I,y,prod,lj,un,rest,other,small⟩ :=
    late n hn nn (within_trans w ⟨e,one,bc⟩ ⟨v',hv',cn⟩)
  have nj : ¬ SameRow Q j o := by
    rintro jo
    obtain ⟨g,hg,lg⟩ := lj
    exact nl (ro_proper w (roc_nonnegative w (count_mul w hd hq dq)) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl jo).mp lg)).1
  obtain ⟨_,hu,nu⟩ := bic_data w prod
  obtain ⟨H,z,part,hz,add⟩ := bic_parts w data path hu rest hn nn total other
  obtain ⟨m,hm,mn⟩ := (rc_cases hn).resolve_left nn
  have nm : ¬ SameRow Q m o := fun mo => bic_nonunit w prod nj
    (count_bound_antisymm w
      (within_trans w un ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_rev ((rc_add_zero w mo).mp (an_swap w mn)))⟩) (be_pos w hu nu))
  obtain ⟨g,_,um⟩ := cd_mul w hu hm
  obtain ⟨a',ha',na',ma⟩ := cd_drop w hm hu (aq_live w um nu nm)
    (aq_comm w um (cd_axis w hm)) (bic_nonunit w prod nj)
  have ng := bds_harmonic_add w (bo_inside w) (be_pos w ha' na') mn ma
  have old : ∀ i z, rc_count Q e o i → Within Q e o i m →
      BOTotal Q e o G i z → BEBox Q e o e r i z := by
    rintro i z hi ⟨f',hf,im⟩ obs
    obtain ⟨g',fg⟩ := plus f' e
    exact ih i hi ⟨g',rc_succ hf fg,roc_live w hf fg,az_rotate w im fg mn⟩ z obs
  have qe := am_one_right w (cd_axis w hq)
  have half := bic_length w hA hB hh hd nd ds gap path one hr hm old prod hq qe dq lj um part hn ng hz
  exact be_reduce w hq nq one hr hn (bo_signed w (bo_sum_data w src) total) qe qr
    (be_add w hq hr hr half (be_more w hn (be_pos w hr nr) small) add ((ri_double w two).mp qr))

#print axioms bic_nonunit
#print axioms bic_hold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

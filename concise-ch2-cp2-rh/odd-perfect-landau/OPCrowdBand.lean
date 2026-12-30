import OPCrowdSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {T : X → X → Prop} {H L : X}

/-- If the number of marks exceeds H times the number of
    possible labels, one label is shared by H distinct marks. -/
theorem op_crowd_band {S : X → Prop} (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (hL : rc_count Q e o L)
    (HL : am_mul Q e o H L h) (prod : OPRowProduct Q e o S i u) (hi : Smaller Q e o h i)
    (resp : ∀ p q q', T p q → SameRow Q q q' → T p q')
    (labels : ∀ p, S p → ∃ q, OPResidueBand Q e o L q ∧ T p q) :
    ∃ q R v, OPResidueBand Q e o L q ∧ OPRowProduct Q e o R H v ∧
      ∀ p, R p → S p ∧ T p q := by
  refine rc_induct hL (fun l => ∀ h i u (S : X → Prop),
    am_mul Q e o H l h → OPRowProduct Q e o S i u → Smaller Q e o h i →
    (∀ p, S p → ∃ q, OPResidueBand Q e o l q ∧ T p q) →
    ∃ q R v, OPResidueBand Q e o l q ∧ OPRowProduct Q e o R H v ∧
      ∀ p, R p → S p ∧ T p q) ?_ ?_ h i u S HL prod hi labels
  · intro l lo h i u S Hl prod hi labels
    have ho := (am_zero w Hl).mpr (.inr lo)
    have ni : ¬ SameRow Q i o := fun io => read_no_back w hi
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev ho))⟩
    obtain ⟨p,sp⟩ := op_crowd_row prod ni
    obtain ⟨q,⟨hq,nq,g,hg,qg⟩,_⟩ := labels p sp
    exact (nq (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl lo).mp qg)).1).elim
  intro l m hl ih lm h i u S Hm prod hi labels
  have pick : ∀ p, S p → T p m ∨ ∃ q, OPResidueBand Q e o l q ∧ T p q := by
    intro p sp
    obtain ⟨q,band,hit⟩ := labels p sp
    rcases hs_row_cases w q m with eq|diff
    · exact .inl (resp p q m hit eq)
    exact .inr ⟨q,(op_band_remove w lm).mpr ⟨band,diff⟩,hit⟩
  obtain ⟨A,B,j,k,x,y,jk,first,rest,left,right⟩ := op_crowd_split w prod pick
  rcases op_bound w hH (op_row_counts w first).1 with Hj|jH
  · obtain ⟨R,v,part,sub⟩ := op_crowd_trim w hH first Hj
    exact ⟨m,R,v,⟨rc_succ hl lm,roc_live w hl lm,o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr am_refl⟩,part,fun p hit => left p (sub p hit)⟩
  obtain ⟨b,hb,Hl⟩ := cd_mul w hH hl
  have bH := ag_distrib w lm Hl (am_one_right w (cd_axis w hH)) Hm
  have bk := (op_bound w (op_row_counts w rest).1 hb).resolve_left fun kb => by
    obtain ⟨a,ha,_,ja⟩ := jH
    exact read_no_back w hi (op_limit_add w kb ⟨a,ha,ja⟩ (an_swap w jk) bH)
  obtain ⟨q,R,v,band,part,sub⟩ := ih b k y B Hl rest bk (fun p bp => (right p bp).2)
  exact ⟨q,R,v,((op_band_remove w lm).mp band).1,part,
    fun p hit => ⟨(right p (sub p hit).1).1,(sub p hit).2⟩⟩

#print axioms op_crowd_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

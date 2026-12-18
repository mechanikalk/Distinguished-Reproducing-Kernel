import RHBalance
import RHAdjoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}

/-- Intrinsic form of the critical line. The unit comes from the datum. -/
def Critical (Q : X → X → Prop) (e o s : X) : Prop :=
  ∃ a, am_star Q e o s a ∧ IntrinsicSum Q s a e

/-- The factor −4 in −4s(1−s) uses the additive inverse and two doublings. -/
def Casimir (Q : X → X → Prop) (e o s c : X) : Prop :=
  ∃ t q u v, IntrinsicSum Q s t e ∧ am_mul Q e o s t q ∧
    IntrinsicSum Q q u o ∧ IntrinsicSum Q u u v ∧ IntrinsicSum Q v v c

theorem line_at (w : rw_marked Q e o f M D P) (sa : am_star Q e o s a) :
    Critical Q e o s ↔ IntrinsicSum Q s a e :=
  ⟨fun ⟨_,sb,h⟩ => (ag_rows w am_refl (am_star_congr w sb sa am_refl) am_refl).mp h,
   fun h => ⟨a,sa,h⟩⟩

theorem casimir_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rs : Aligned Q e s) :
    ∃ c, Aligned Q e c ∧ ∀ z, Casimir Q e o s z ↔ z=c := by
  have g := an_group w
  obtain ⟨t,st⟩ := g.reversible.onto s e
  have rt := az_diff_axis w rs am_unit st
  obtain ⟨q,sq,_⟩ := am_total w rs t
  have rq := am_closed w sq rt
  obtain ⟨u,neg,_⟩ := g.inverse q
  have ru := az_diff_axis w rq (am_null w) neg
  obtain ⟨v,rv,twice,_⟩ := ah_sum w ru ru
  obtain ⟨c,rc,four,_⟩ := ah_sum w rv rv
  refine ⟨c,rc,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨a,b,i,j,h,m,n,d,p⟩
    have at' := g.cancel h st am_refl
    have bq := am_congr w m sq am_refl at'
    have iu := an_unique w ((ag_rows w bq am_refl am_refl).mp n) neg
    have jv := g.single ((ag_rows w iu iu am_refl).mp d) twice
    exact pin (rw_exact pin rc) (g.single ((ag_rows w jv jv am_refl).mp p) four)
  rintro rfl
  exact ⟨t,q,u,v,st,sq,neg,twice,four⟩

theorem real_double (w : rw_marked Q e o f M D P) (rx : Aligned Q e x)
    (xx : IntrinsicSum Q x x y) : am_star Q e o y y ↔ am_star Q e o x x := by
  refine ⟨?_,fun r => ap_star_add w r r xx xx⟩
  intro r
  obtain ⟨a,_,xa,_,_⟩ := am_star_total w rx
  obtain ⟨b,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have by' := am_star_congr w (ap_star_add w xa xa xx aa) r am_refl
  exact am_star_move w xa am_refl (ri_half_unique w aa xx by')

theorem real_negative (w : rw_marked Q e o f M D P) (rx : Aligned Q e x)
    (xy : IntrinsicSum Q x y o) : am_star Q e o y y → am_star Q e o x x := by
  intro yy
  obtain ⟨a,_,xa,_,_⟩ := am_star_total w rx
  obtain ⟨b,ay⟩ := (an_group w).reversible.toProbeSum.total a y
  have bo := am_star_congr w (ap_star_add w xa yy xy ay) am_star_zero am_refl
  have ax := (an_group w).cancel (an_swap w ay) (an_swap w xy) bo
  exact am_star_move w xa am_refl ax

/-- Reality alone includes every real parameter. The extra branch is
    essential for the exact biconditional. -/
theorem casimir_real (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : Casimir Q e o s c) :
    am_star Q e o c c ↔ am_star Q e o s s ∨ Critical Q e o s := by
  obtain ⟨t,q,u,v,st,prod,neg,twice,four⟩ := h
  have rs := ad_axis w prod
  have rt := az_diff_axis w rs am_unit st
  have rq := am_closed w prod rt
  have ru := az_diff_axis w rq (am_null w) neg
  obtain ⟨a,ra,sa,_,_⟩ := am_star_total w rs
  obtain ⟨b,_,tb,_,_⟩ := am_star_total w rt
  have qr : am_star Q e o u u ↔ am_star Q e o q q :=
    ⟨real_negative w rq neg,real_negative w ru (an_swap w neg)⟩
  have mid := ((real_double w (an_sum_axis w ru ru twice) four).trans
    (real_double w ru twice)).trans (qr.trans (normalized_casimir_real w pin st sa tb prod))
  refine mid.trans ⟨?_,?_⟩
  · rintro (rfl|line)
    · exact .inl sa
    exact .inr ⟨a,sa,line⟩
  rintro (real|line)
  · exact .inl (pin (rw_exact pin ra) (am_star_congr w real sa am_refl))
  exact .inr ((line_at w sa).mp line)

/-- A common diagonal entry for the complementary points can be read
    on either face, including at the two degenerate parameter values. -/
theorem channel_diagonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (face : (∀ i j k, K i j k ↔ ac_compact Q e o i j k) ∨
      (∀ i j k, K i j k ↔ ac_partner Q e o i j k))
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) :
    (∃ z, K s s z ∧ K t t z) ↔ Critical Q e o s := by
  have rt := az_diff_axis w rs am_unit st
  obtain ⟨a,_,sa,_,_⟩ := am_star_total w rs
  obtain ⟨b,rb,tb,_,_⟩ := am_star_total w rt
  obtain ⟨m,sm,_⟩ := am_total w rs a
  obtain ⟨n,tn,_⟩ := am_total w rt b
  have ms := hs_pair_product w (am_star_rev w sa) sm
  have nt := hs_pair_product w (am_star_rev w tb) tn
  have eq := (channel_balance w pin st sa tb sm tn).trans (line_at w sa).symm
  refine ⟨fun hit => eq.mp (pin (rw_exact pin (am_closed w tn rb))
    (ap_unique w (hs_single_diagonal w face hit ms) nt)),?_⟩
  intro line
  have mn := eq.mpr line
  subst n
  have lift {h} (p : ap_value Q e o s s h) : ap_value Q e o t t h :=
    ap_compat w nt am_refl am_refl (ap_unique w ms p)
  rcases face with k|l
  · obtain ⟨z,⟨h,p,g⟩,_⟩ := (ac_total w s s).1
    exact ⟨z,(k s s z).mpr ⟨h,p,g⟩,(k t t z).mpr ⟨h,lift p,g⟩⟩
  obtain ⟨z,⟨h,i,j,p,g⟩,_⟩ := (ac_total w s s).2
  exact ⟨z,(l s s z).mpr ⟨h,i,j,p,g⟩,(l t t z).mpr ⟨h,i,j,lift p,g⟩⟩

#print axioms casimir_total
#print axioms casimir_real
#print axioms channel_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

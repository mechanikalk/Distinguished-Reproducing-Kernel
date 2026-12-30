import RHShift
import RHScalarNorm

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

/-- The same actual column answers both questions. The output names
    are not required to be distinct representatives of their rows. -/
def RRShared (Q : X → X → Prop) (e o s t a b : X) : Prop :=
  ∃ p, ap_value Q e o s p a ∧ ap_value Q e o t p b

/-- For s+t=1, precisely the pairs with t a = s b have a common
    column. The converse constructs a column from the sum a+b.
    This includes either endpoint of the complementary pair. -/
theorem rr_probe_cross (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    RRShared Q e o s t a b ↔
      ∃ c, am_mul Q e o t a c ∧ am_mul Q e o s b c := by
  have rt := az_diff_axis w rs am_unit st
  constructor
  · rintro ⟨p,sa,tb⟩
    obtain ⟨x,sx,_⟩ := am_total w rs t
    obtain ⟨c,tc,_⟩ := am_total w rt a
    obtain ⟨d,sd,_⟩ := am_total w rs b
    have dc := ap_unique w (ap_linear w tb sx sd)
      (ap_linear w sa (aq_comm w sx rt) tc)
    exact ⟨c,tc,am_move w sd am_refl am_refl dc⟩
  rintro ⟨c,ta,sb⟩
  obtain ⟨z,rz,ab,_⟩ := ah_sum w ra rb
  obtain ⟨p,_,zp,_⟩ := am_star_total w rz
  obtain ⟨i,si,_⟩ := am_total w rs a
  obtain ⟨j,tj,_⟩ := am_total w rt b
  obtain ⟨x,sx,_⟩ := am_total w rs z
  obtain ⟨y,ty,_⟩ := am_total w rt z
  have g := an_group w
  have xa := g.single (ag_distrib w ab si sb sx) (ad_right w g st si ta am_one_left)
  have yb := g.single (ag_distrib w ab ta tj ty) (ad_right w g st sb tj am_one_left)
  exact ⟨p,hs_pair_product w zp (am_move w sx am_refl am_refl xa),
    hs_pair_product w zp (am_move w ty am_refl am_refl yb)⟩

/-- A common unit reading is possible exactly at the midpoint. -/
theorem rr_probe_unit (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) :
    RRShared Q e o s t e e ↔ SameRow Q s t := by
  have te := am_one_right w (az_diff_axis w rs am_unit st)
  have se := am_one_right w rs
  apply Iff.trans (rr_probe_cross w rs st am_unit am_unit)
  constructor
  · rintro ⟨c,tc,sc⟩
    exact am_trans (am_congr w se sc am_refl am_refl) (am_congr w tc te am_refl am_refl)
  exact fun h => ⟨t,te,am_move w se am_refl am_refl h⟩

/-- Every scalar reading can be realized at any nonblank scalar row.
    This is pointwise existence, without choosing a family of probes. -/
theorem rr_probe_onto (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (live : ¬ SameRow Q s o) (ra : Aligned Q e a) :
    ∃ p, ap_value Q e o s p a := by
  obtain ⟨z,zs⟩ := ap_divide w rs ra live
  obtain ⟨p,_,zp,_⟩ := am_star_total w (ad_axis w zs)
  exact ⟨p,hs_pair_product w zp (aq_comm w zs rs)⟩

/-- All common-probe pairs, without assuming the second reading to be
    linear in the first. Their graph is exactly multiplication by t/s. -/
theorem rr_probe_graph (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (live : ¬ SameRow Q s o)
    (mul : am_mul Q e o r s t) (ra : Aligned Q e a) :
    RRShared Q e o s t a b ↔ am_mul Q e o r a b := by
  constructor
  · rintro ⟨p,sa,tb⟩
    obtain ⟨c,rc,_⟩ := am_total w (ad_axis w mul) a
    exact am_move w rc am_refl am_refl (ap_unique w (ap_linear w sa mul rc) tb)
  intro rb
  obtain ⟨p,sa⟩ := rr_probe_onto w rs live ra
  exact ⟨p,sa,ap_linear w sa mul rb⟩

/-- At complementary rows, the two norms differ exactly when the
    row disagrees with its adjoint complement. No separation of names. -/
theorem rr_probe_balance (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (sm : NormAt Q e o s m) (tn : NormAt Q e o t n) :
    SameRow Q m n ↔ Critical Q e o s := by
  obtain ⟨a,sa,ma⟩ := sm
  obtain ⟨b,tb,nb⟩ := tn
  have rs := ad_axis w ma
  have rb := am_star_axis w (am_star_rev w tb)
  obtain ⟨h,sh,_⟩ := am_total w rs b
  have first := an_swap w (ag_distrib w (conjugate_split w st sa tb) ma sh (am_one_right w rs))
  have second := ag_distrib w st (aq_comm w sh rb) (aq_comm w nb rb) (am_one_right w rb)
  have g := an_group w
  constructor
  · intro mn
    have sb := g.single ((ag_rows w am_refl mn am_refl).mp first) second
    exact ⟨a,sa,(ag_rows w (am_rev sb) am_refl am_refl).mp (an_swap w (conjugate_split w st sa tb))⟩
  intro line
  have sb := g.cancel (an_swap w ((line_at w sa).mp line)) (conjugate_split w st sa tb) am_refl
  exact g.cancel first second sb

/-- The unique directional multiplier has norm one exactly on the
    critical locus. The denominator row must be live, the numerator need not be. -/
theorem rr_probe_critical (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e)
    (live : ¬ SameRow Q s o) (mul : am_mul Q e o r s t) :
    NormAt Q e o r e ↔ Critical Q e o s := by
  obtain ⟨m,sm⟩ := scalar_norm w rs
  obtain ⟨n,tn⟩ := scalar_norm w (am_closed w mul rs)
  apply Iff.trans _ (rr_probe_balance w st sm tn)
  constructor
  · intro re
    exact am_congr w am_one_left (norm_mul w re sm mul tn) am_refl am_refl
  intro mn
  obtain ⟨q,rq⟩ := scalar_norm w (ad_axis w mul)
  obtain ⟨a,sa,ma⟩ := sm
  have rm := am_closed w ma (am_star_axis w (am_star_rev w sa))
  have qm := norm_mul w rq ⟨a,sa,ma⟩ mul tn
  have ne := fun mz => live ((norm_zero w (show NormAt Q e o s m from ⟨a,sa,ma⟩)).mp mz)
  have eq := (am_cancel w ne (am_one_right w rm) (aq_comm w qm rm)).mpr mn
  obtain ⟨u,ru,qu⟩ := rq
  exact ⟨u,ru,am_move w qu am_refl am_refl (am_rev eq)⟩

/-- The same multiplier compares the signed chart factors. For d=s−t
    they are a=1+d=2s and b=1−d=2t. -/
theorem rr_probe_signed (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (td : IntrinsicSum Q t d s)
    (ea : IntrinsicSum Q e d a) (be : IntrinsicSum Q b d e)
    (rr : Aligned Q e r) : am_mul Q e o r a b ↔ am_mul Q e o r s t := by
  have sa := az_rotate w st td ea
  obtain ⟨m,tm⟩ := (an_group w).reversible.toProbeSum.total t t
  have me := defect_assoc w tm td (an_swap w st)
  have mb := (an_group w).cancel (an_swap w me) (an_swap w be) am_refl
  have tb := (ag_rows w am_refl am_refl mb).mp tm
  constructor
  · intro ab
    obtain ⟨j,rj,_⟩ := am_total w rr s
    have jt := ri_half_unique w (ag_distrib w sa rj rj ab) tb am_refl
    exact am_move w rj am_refl am_refl jt
  intro rt
  obtain ⟨j,rj,_⟩ := am_total w rr a
  have jb := (an_group w).single (ag_distrib w sa rt rt rj) tb
  exact am_move w rj am_refl am_refl jb

/-- Exchanging the ordered inputs inverts the nonzero multiplier. -/
theorem rr_probe_reverse (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (live : ¬ SameRow Q s o)
    (mul : am_mul Q e o r s t) (back : am_mul Q e o v t s) :
    am_mul Q e o v r e := by
  obtain ⟨c,vc,_⟩ := am_total w (ad_axis w back) r
  have cs := am_compose w vc mul back
  have ce := (am_cancel w live (aq_comm w cs rs) (am_one_right w rs)).mpr am_refl
  exact am_move w vc am_refl am_refl ce

#print axioms RRShared
#print axioms rr_probe_cross
#print axioms rr_probe_unit
#print axioms rr_probe_onto
#print axioms rr_probe_graph
#print axioms rr_probe_balance
#print axioms rr_probe_critical
#print axioms rr_probe_signed
#print axioms rr_probe_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH


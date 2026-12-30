import OPBandHigh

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

/-- Cube the product through the endpoint. Use a positive
    exponent divisible by every positive count through its
    square. No condition is imposed on the resulting residues. -/
def OPBandProjector (Q : X → X → Prop) (e o m v : X) : Prop :=
  ∃ a l b s t, OPRowProduct Q e o (OPResidueBand Q e o m) m a ∧
    am_mul Q e o a a l ∧ am_mul Q e o l a b ∧ am_mul Q e o m m s ∧
    (¬ SameRow Q t o) ∧
    (∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d s → CountDvd Q e o d t) ∧
    rpow_at Q e o b t v

/-- Use the product already built for the first band test. -/
theorem op_projector_exists (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) : ∃ v, OPBandProjector Q e o m v := by
  obtain ⟨_,_,a,l,prod,aa,_⟩ := op_band_value w hm
  have ha := (op_row_counts w prod).2
  obtain ⟨b,hb,la⟩ := cd_mul w (count_mul w ha ha aa) ha
  obtain ⟨s,hs,mm⟩ := cd_mul w hm hm
  obtain ⟨t,ht,nt,all⟩ := count_common_multiple w hs
  obtain ⟨v,_,bt,_⟩ := rpow_total w (cd_axis w hb) ht
  exact ⟨v,a,l,b,s,t,prod,aa,la,mm,nt,all,bt⟩

/-- Every allowed choice gives a positive count. -/
theorem op_projector_live (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v) :
    rc_count Q e o m ∧ rc_count Q e o v ∧ ¬ SameRow Q v o := by
  obtain ⟨a,l,b,s,t,prod,aa,la,_,_,_,pow⟩ := proj
  obtain ⟨hm,ha⟩ := op_row_counts w prod
  have na : ¬ SameRow Q a o := by
    refine op_row_induct prod (fun U _ x => (∀ j, U j → ¬ SameRow Q j o) → ¬ SameRow Q x o)
      ?_ ?_ (fun _ hit => hit.2.1)
    · exact fun _ _ _ _ _ xe _ xo => am_one_live w (am_trans (am_rev xe) xo)
    intro U V j i k x y hit _ drop _ prev _ jx live
    exact aq_live w jx (live j hit) (prev (fun z hz => live z ((drop z).mp hz).1))
  have nb := aq_live w la (aq_live w aa na na) na
  refine ⟨hm,op_period_power_count w (count_mul w (count_mul w ha ha aa) ha la) pow,?_⟩
  refine rpow_induct pow (fun _ z => ¬ SameRow Q z o) ?_ ?_
  · exact fun _ _ _ ze zo => am_one_live w (am_trans (am_rev ze) zo)
  exact fun _ _ _ _ _ prev _ step => aq_live w step nb prev

/-- Every prime of a norm lying above the endpoint sees a unit. -/
theorem op_projector_high (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v) (hx : rc_count Q e o x) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hp : CountPrime Q e o p) (mp : Smaller Q e o m p)
    (pn : CountDvd Q e o p n) : CongruentCount Q e o p v e := by
  obtain ⟨a,l,b,s,t,prod,aa,la,mm,_,all,pow⟩ := proj
  exact op_band_high w prod aa la mm all pow hx xm xx ce hp mp pn

#print axioms OPBandProjector
#print axioms op_projector_exists
#print axioms op_projector_live
#print axioms op_projector_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import OPBandPrime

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

/-- The product of the positive rows through m, raised to
    the square of that same product. No primality test occurs. -/
def OPBandValue (Q : X → X → Prop) (e o m v : X) : Prop :=
  ∃ a l, OPRowProduct Q e o (OPResidueBand Q e o m) m a ∧
    am_mul Q e o a a l ∧ rpow_at Q e o a l v

/-- Form the product and power before testing any row. -/
theorem op_band_value (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ v, rc_count Q e o v ∧ OPBandValue Q e o m v := by
  have rows : ∃ a, OPRowProduct Q e o (OPResidueBand Q e o m) m a := by
    refine rc_induct hm (fun i => ∃ a, OPRowProduct Q e o (OPResidueBand Q e o i) i a) ?_ ?_
    · intro i io
      refine ⟨e,?_⟩
      intro R start _
      refine start _ _ _ ?_ io am_refl
      rintro x ⟨hx,nx,g,hg,xg⟩
      exact nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hg)
        ((ag_rows w am_refl am_refl io).mp xg)).1
    rintro i j hi ⟨x,old⟩ ij
    have hj := rc_succ hi ij
    obtain ⟨y,_,jx⟩ := cd_mul w hj (op_row_counts w old).2
    exact ⟨y,op_row_push hj ⟨hj,roc_live w hi ij,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
      (fun _ => op_band_remove w ij) old ij jx⟩
  obtain ⟨a,prod⟩ := rows
  have ha := (op_row_counts w prod).2
  obtain ⟨l,hl,aa⟩ := cd_mul w ha ha
  obtain ⟨v,_,pow,_⟩ := rpow_total w (cd_axis w ha) hl
  exact ⟨v,op_period_power_count w ha pow,a,l,prod,aa,pow⟩

/-- The same value works for all positive inputs through m. -/
theorem op_band_test (w : rw_marked Q e o f M D P)
    (value : OPBandValue Q e o m v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e p) :
    CongruentCount Q e o p v e ↔ Smaller Q e o m p ∧ CountCover Q e o p := by
  obtain ⟨a,l,prod,aa,pow⟩ := value
  obtain ⟨hm,ha⟩ := op_row_counts w prod
  obtain ⟨na,all,_⟩ := op_band_all w prod
  exact ⟨op_band_back w hx nx xx be hm xm ha all (rpow_count pow) (aq_live w aa na na) pow,
    fun hit => op_band_forward w hx nx xx be xm prod aa pow hit.1 hit.2⟩

#print axioms OPBandValue
#print axioms op_band_value
#print axioms op_band_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

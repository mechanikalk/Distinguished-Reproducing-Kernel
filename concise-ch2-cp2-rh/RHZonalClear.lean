import RHZonalDenominator
import RHZonalTermination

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

/-- Each forward step divides by the product of two successor counts.
    Rationality therefore holds even when the label is nonintegral or
    the sequence does not terminate. -/
theorem zcoeff_rational (w : rw_marked Q e o f M D P) (hl : ZRational Q e o l)
    (path : ZCoeff Q e o l j a) : ZRational Q e o a := by
  refine path (fun _ x => ZRational Q e o x) (zr_whole w (.inl (count_one w))) ?_
  rintro i k x y hi _ hx ⟨r,t,q,u,v,ik,kr,ir,lq,qx,prod,vy⟩
  have hk := rc_succ hi ik
  have hr := rc_succ hk kr
  have ht := zr_whole w (.inl (count_mul w hi hr ir))
  have hu := zr_mul w (zr_sub w ht hl lq) hx qx
  exact zr_div w (count_mul w hk hr prod)
    (aq_live w prod (roc_live w hi ik) (roc_live w hk kr)) hu vy

/-- A single nonzero count clears every coefficient, including the
    full zero tail after the last nonzero term. -/
theorem zcoeff_denominator (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (label : ZLabel Q e o n l) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ j a, ZCoeff Q e o l j a → ∃ x, Whole Q e o x ∧ am_mul Q e o d a x := by
  have hl := zr_whole w (.inl (zlabel_count w hn label))
  obtain ⟨d,hd,nd,clear⟩ := zr_denominator w pin (A := ZCoeff Q e o l)
    (fun _ _ _ => zcoeff_rational w hl) (fun _ _ _ _ => zcoeff_single w pin)
    (fun _ => zcoeff_total w pin (zr_axis w hl)) hn
  refine ⟨d,hd,nd,?_⟩
  intro j a path
  rcases ro_cases w a with ao|na
  · exact ⟨o,.inl (rc_null am_refl),am_move w (am_zero_right w (am_star_axis w (rc_self w hd)))
      am_refl (am_rev ao) am_refl⟩
  exact clear j a (zcoeff_count path) ((zcoeff_support w pin hn label path).mp na) path

#print axioms zcoeff_rational
#print axioms zcoeff_denominator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

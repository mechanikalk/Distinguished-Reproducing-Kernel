import RHBandReturn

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

/-- The zonal label j(j+2) uses the same count and unit as the band. -/
def ZLabel (Q : X → X → Prop) (e o j l : X) :=
  ∃ m n, IntrinsicSum Q j e m ∧ IntrinsicSum Q m e n ∧ am_mul Q e o j n l

theorem zlabel_total (w : rw_marked Q e o f M D P) (hj : rc_count Q e o j) :
    ∃ l, ZLabel Q e o j l := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,jm⟩ := add j e
  obtain ⟨n,mn⟩ := add m e
  obtain ⟨l,jn,_⟩ := am_total w (am_star_axis w (rc_self w hj)) n
  exact ⟨l,m,n,jm,mn,jn⟩

theorem zlabel_count (w : rw_marked Q e o f M D P) (hj : rc_count Q e o j)
    (label : ZLabel Q e o j l) : rc_count Q e o l := by
  obtain ⟨_,_,jm,mn,jn⟩ := label
  exact count_mul w hj (rc_succ (rc_succ hj jm) mn) jn

theorem zlabel_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (first : ZLabel Q e o j l) (second : ZLabel Q e o j r) :
    l = r := by
  have rr := am_star_axis w (rc_self w (zlabel_count w hj second))
  obtain ⟨_,_,jm,mn,jn⟩ := first
  obtain ⟨_,_,ju,uv,jv⟩ := second
  have eq := (an_group w).single ((ag_rows w ((an_group w).single jm ju) am_refl am_refl).mp mn) uv
  exact pin (rw_exact pin rr) (am_congr w jn jv am_refl eq)

/-- Completing the square turns the shifted label into the square
    of the successor. This identity also holds for signed inputs. -/
theorem zlabel_square (w : rw_marked Q e o f M D P)
    (label : ZLabel Q e o j l) (jm : IntrinsicSum Q j e m) (lu : IntrinsicSum Q l e u) :
    am_mul Q e o m m u := by
  obtain ⟨a,n,ja,an',jn⟩ := label
  have mn := (ag_rows w ((an_group w).single ja jm) am_refl am_refl).mp an'
  have rj := ad_axis w jn
  obtain ⟨t,jm',_⟩ := am_total w rj m
  have tj := ag_distrib w mn jm' (am_one_right w rj) jn
  have tm := (rc_add_step w jm tj).mpr lu
  have rm := an_sum_axis w rj am_unit jm
  obtain ⟨s,mm,_⟩ := am_total w rm m
  exact am_move w mm am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) jm jm' am_one_left mm) tm)

theorem zlabel_injective (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (hk : rc_count Q e o k)
    (first : ZLabel Q e o j l) (second : ZLabel Q e o k l) : j = k := by
  obtain ⟨m,jm⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨n,kn⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨u,lu⟩ := (an_group w).reversible.toProbeSum.total l e
  have eq := (rr_square_split w (zlabel_square w first jm lu) (zlabel_square w second kn lu)).resolve_right
    (fun z => roc_live w hj jm (ro_proper w (roc_nonnegative w (rc_succ hj jm))
      (roc_nonnegative w (rc_succ hk kn)) z).1)
  exact pin (rw_exact pin (am_star_axis w (rc_self w hk))) (rc_injective w jm kn eq)

#print axioms ZLabel
#print axioms zlabel_total
#print axioms zlabel_count
#print axioms zlabel_unique
#print axioms zlabel_square
#print axioms zlabel_injective
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

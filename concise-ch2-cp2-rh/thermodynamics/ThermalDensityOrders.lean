import ThermalDensityFacts
import ThermalJoin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Test a candidate by multiplying it by the observed spread
    and composing in both orders with one measured reference shell. -/
theorem thermal_density_orders (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) (hj : am_mul Q e o h j R)
    (ref : ShellRow Q e o K L y k s A F i) (ni : ¬SameRow Q i o) :
    ∀ a, (∃ l J, am_mul Q e o t a l ∧ ShellOrders Q e o d c l A F i J) ↔ SameRow Q a R := by
  obtain ⟨q,read⟩ := row.2.1
  obtain ⟨_,_,_,_,tr,_⟩ := thermal_density_facts w k' l' row read hj
  have nt := (inverse_positive w (compact_positive w row.1)
    (am_reverse w (radial_inverse w row.1 read))).2
  have test := thermal_order_iff w k' l' row ref ni
  intro a
  constructor
  · rintro ⟨l,J,ta,orders⟩
    exact (am_cancel w nt ta tr).mpr ((test l).mp ⟨J,orders⟩)
  intro eq
  obtain ⟨J,orders⟩ := (test j).mpr am_refl
  exact ⟨j,J,am_move w tr am_refl (am_rev eq) am_refl,orders⟩

/-- Away from the origin the bare curvature j=dq is strictly
    smaller than the value selected after correcting for spread. -/
theorem thermal_density_gap (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) (hj : am_mul Q e o h j R) (nx : ¬SameRow Q x o) :
    ro_real_square Q e o j ∧ ro_less Q e o j R := by
  obtain ⟨q,read⟩ := row.2.1
  obtain ⟨_,nj,_,_,_,zero,_⟩ := thermal_density_facts w k' l' row read hj
  have pj : ro_positive Q e o j :=
    ⟨nj,fun jo => nx (zero.mp ((am_zero w hj).mpr (.inr jo)))⟩
  obtain ⟨a,xx,_⟩ := ap_total w x x
  have cell : RadialCell Q e o h q a := ⟨x,t,row.1,xx,read⟩
  obtain ⟨_,_,na,ea,_⟩ := thermal_cell_read w cell
  have eh : ro_less Q e o e h := ⟨a,⟨na,fun ao => nx ((ah_anisotropic w xx).mp ao)⟩,ea⟩
  exact ⟨nj,(ro_dilate w pj (am_one_right w (am_star_axis w (ro_self w nj)))
    (aq_comm w hj (am_star_axis w (ro_self w nj)))).mp eh⟩

#print axioms thermal_density_orders
#print axioms thermal_density_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

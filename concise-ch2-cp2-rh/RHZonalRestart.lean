import RHZonalPresentation
import RHZonalGeometry
import RHZonalBands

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Reopen one and the same scale relation from either face. The
    restart criterion is the endpoint class of hs_exact_restart. -/
def ZonalRestart (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :=
  let L := hs_dual K
  let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
  (∀ x y z, hs_dual L x y z ↔ K x y z) ∧
  (∀ z b a, S z b a ↔ ∃ c, S z e c ∧ am_mul Q e o c b a) ∧
  (∀ x y a, K x y a ↔ ∃ z, ap_value Q e o x y z ∧ S z e a) ∧
  (∀ x y b, L x y b ↔ ∃ z t, ap_value Q e o x y z ∧ IntrinsicSum Q z t o ∧
    (S t b e ∨ (S t e o ∧ SameRow Q b o))) ∧
  (∀ z, Aligned Q e z → ((¬ ∃ b, S z b e) ↔ IntrinsicSum Q e z o)) ∧
  (∀ a, (K o o a ↔ a = e) ∧ (L o o a ↔ a = e)) ∧
  ∀ R : X → X → Prop, Equivalent R (Links K) ∨ Equivalent R (Links L) →
    Concise.ContactInput.datum R ∧ hs_shared R e K L ∧ Origin R o ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R e o sign a x b y q t) ∧
    (∀ j, rc_count Q e o j ↔ rc_count R e o j) ∧
    (∀ j l, ZLabel Q e o j l ↔ ZLabel R e o j l) ∧
    (∀ l j k a b, ZStep Q e o l j k a b ↔ ZStep R e o l j k a b) ∧
    (∀ l j a, ZCoeff Q e o l j a ↔ ZCoeff R e o l j a)

theorem zonal_restart (sol : rax_solution Q e K (hs_dual K)) (pin : DistinctAxis Q e)
    (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, hs_dual K x y z ↔ ac_partner Q e o x y z) :
    ZonalRestart Q e o K := by
  obtain ⟨a,oa,scale⟩ := hs_exact_scale_relation sol
  have eq := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp oa)
  subst a
  obtain ⟨act,left,right,pole⟩ := scale
  refine ⟨(hs_group_duality sol).2,act,left,right,pole,
    fun _ => zonal_unit w pin k' l',?_⟩
  intro R side
  obtain ⟨sol',pin',datum⟩ := hs_exact_decode sol pin R side
  obtain ⟨_,origin,graphs⟩ := zonal_return w pin k' l' sol'
  have reads := (hs_exact_metric_return w pin k' l' sol').2.2.2.1
  exact ⟨datum,hs_at_pair sol' pin',origin,reads,graphs⟩

#print axioms ZonalRestart
#print axioms zonal_restart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

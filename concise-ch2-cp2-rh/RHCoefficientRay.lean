import RHReversalLaws
import RHDeletionPair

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- The relation n b + z a = 0 uses the undeleted coefficient a and
    the paired coefficient b. It does not select a root of a quadratic. -/
def CoefficientShift (Q : X → X → Prop) (e o n a b z : X) :=
  ∃ r t, am_mul Q e o n b r ∧ am_mul Q e o z a t ∧ IntrinsicSum Q r t o

theorem coefficient_shift (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nn : am_star Q e o n n) (nz : ¬ SameRow Q n o)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (rb : Aligned Q e b) :
    ∃ z, Aligned Q e z ∧ CoefficientShift Q e o n a b z ∧
      (∀ u, CoefficientShift Q e o n a b u → u = z) ∧
      (SymmetricRead Q K L b a ↔ am_star Q e o z z) := by
  obtain ⟨r,nb,_⟩ := am_total w (am_star_axis w nn) b
  obtain ⟨t,rt⟩ := (an_group w).reversible.onto r o
  obtain ⟨z,za⟩ := ap_divide w ra (az_diff_axis w (am_closed w nb rb) (am_null w) rt) na
  have rz := ad_axis w za
  refine ⟨z,rz,⟨r,t,nb,za,rt⟩,?_,coefficient_reality w k' l' nn nz ra na rb nb za rt⟩
  rintro u ⟨i,j,ni,ua,ij⟩
  have eq := an_unique w ((ag_rows w (am_congr w ni nb am_refl am_refl) am_refl am_refl).mp ij) rt
  exact pin (rw_exact pin rz) ((am_cancel w na (aq_comm w ua ra) (aq_comm w za ra)).mpr eq)

/-- One compact measurement reads two independent shifts. Both shifts
    are constructed at every allowable input, even for b=0 or c=0. -/
theorem coefficient_ray (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pn : ro_positive Q e o n) (pm : ro_positive Q e o m)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (rb : Aligned Q e b) (rc : Aligned Q e c) :
    ∃ z t q, Aligned Q e z ∧ Aligned Q e t ∧
      CoefficientShift Q e o n a b z ∧ CoefficientShift Q e o m a c t ∧
      (∀ u, CoefficientShift Q e o n a b u → u = z) ∧
      (∀ v, CoefficientShift Q e o m a c v → v = t) ∧
      MirrorReading Q e o f a b c q ∧
      (∀ r, MirrorReading Q e o f a b c r → r = q) ∧
      (q = o ↔ am_star Q e o z z ∧ am_star Q e o t t) := by
  obtain ⟨z,rz,hz,uz,sz⟩ := coefficient_shift w pin k' l' (ro_self w pn.1) pn.2 ra na rb
  obtain ⟨t,rt,ht,ut,st⟩ := coefficient_shift w pin k' l' (ro_self w pm.1) pm.2 ra na rc
  obtain ⟨q,read⟩ := mirror_exists w ra na rb rc
  have eq := (mirror_exact w pin k' l' na read).1
  have id : hp_smul Q e o e (a,b,c) (a,b,c) := ⟨am_one_left,am_one_left,am_one_left⟩
  exact ⟨z,t,q,rz,rt,hz,ht,uz,ut,read,
    fun _ other => mirror_value w pin (am_one_live w) id other read,
    eq.trans ⟨fun h => ⟨sz.mp h.1,st.mp h.2⟩,fun h => ⟨sz.mpr h.1,st.mpr h.2⟩⟩⟩

#print axioms CoefficientShift
#print axioms coefficient_shift
#print axioms coefficient_ray
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

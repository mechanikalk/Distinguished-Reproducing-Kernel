import RHObliqueCriterion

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

/-- All tests are made on the graph recovered from the mixed form.
    The input column B may also serve as the single norm probe. -/
def ObliqueReading (Q : X → X → Prop) (e o f : X) (A B : X × X) (q t : X) :=
  let R := Oblique Q e o true A B
  let S := Oblique Q e o true B A
  let D := ObliqueSkew Q e o true A B
  hs_defined Q e R ∧
  (∀ U V W, R U V → R U W → SameRow Q V.1 W.1 ∧ SameRow Q V.2 W.2) ∧
  (∀ U V, Chain R R U V ↔ R U V) ∧
  (∀ a, CarrierTrace Q e o f R a ↔ a = e) ∧
  FormAdjoint Q e o true R S ∧
  (Contractive Q e o R ↔ FormAdjoint Q e o true R R) ∧
  (Contractive Q e o R ↔ ∃ V b c g, R B V ∧ hs_form Q e o true B B b ∧
    hs_form Q e o true V V c ∧ IntrinsicSum Q c g b ∧ ro_real_square Q e o g) ∧
  (FormAdjoint Q e o true R R ↔ q = o) ∧
  ∃ r z c d g, CarrierTrace Q e o f (Chain R S) r ∧ am_mul Q e o r t e ∧
    CarrierTrace Q e o f (Chain D D) z ∧ IntrinsicSum Q r r c ∧ IntrinsicSum Q e e d ∧
    IntrinsicSum Q c z d ∧ IntrinsicSum Q e g r ∧ ro_real_square Q e o g ∧
    (z = o ↔ r = e) ∧ (r = e ↔ q = o)

theorem oblique_reading (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o true A.1 A.2 B.1 B.2 q t) (live : ¬ hs_form Q e o true A B o) :
    ObliqueReading Q e o f A B q t := by
  obtain ⟨⟨_,_,_,_,ab,ba,_,_,_,_,_,_,_,prod⟩,_⟩ := (gram_read (A₁:=A) (A₂:=B) w).mp read
  have na := fun z => live ((hs_zero w ab).mp z)
  have nb := fun z => na ((aq_star_zero w (hs_adjoint w ab ba)).mp z)
  have nt := fun z => live ((hs_incident w read).mp z)
  obtain ⟨r,_,_,_,_,rt,_⟩ := am_inverse w (ad_axis w prod) nt
  obtain ⟨z,tr⟩ := oblique_skew_total w ab na ba nb
  obtain ⟨c,d,rc,ed,cz⟩ := oblique_skew_square w pin read live rt tr
  obtain ⟨g,eg,sg,_⟩ := oblique_excess w read rt
  obtain ⟨adj,test⟩ := oblique_criterion w ab na
  exact ⟨fun _ => oblique_total w ab na,fun _ _ _ => oblique_single w,
    fun _ _ => oblique_idempotent w,fun _ => oblique_trace w pin ab na,oblique_adjoint w,
    adj,test,(oblique_self w ab na).trans (exact_column_iff w pin read).symm,
    r,z,c,d,g,(oblique_norm_trace w pin read live).mpr rt,rt,tr,rc,ed,cz,eg,sg,
    oblique_skew_zero w pin read live rt tr⟩

#print axioms ObliqueReading
#print axioms oblique_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

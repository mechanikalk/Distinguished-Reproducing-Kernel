import RHCurvatureTrace
import RHMetricDomain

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem tangent_origin (w : rw_marked Q e o f M D P) (sign : Bool) :
    TangentPair Q e o sign o o e e e := by
  have base := (radial_origin w sign o).1
  obtain ⟨a,h⟩ := signed_total w sign o e
  have eo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  exact ⟨e,(response_iff w).mpr ⟨fun g => am_one_live w (hs_unique w base g),
    e,e,base,⟨a,o,h,am_zero_right w (signed_axis w h),eo⟩,am_one_left⟩,ap_scalar w am_unit⟩

/-- Read the coefficient directly from the first trace of the actual
    connection change. There is no power comparison in this step. -/
theorem ricci_weight (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b) (sign : Bool) (k : X) :
    (∃ s, RicciTensor Q e o f sign o o e e s ∧ hs_sign Q o sign k s) ↔ k = b := by
  have rb := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have test {s : X} : RicciTensor Q e o f sign o o e e s ↔ hs_sign Q o sign b s := ricci_tensor (s:=s) w (tangent_origin w sign) two three
  constructor
  · rintro ⟨s,h,g⟩
    exact pin (rw_exact pin rb) (hs_sign_unique w (hs_reverse_sign w g)
      (hs_reverse_sign w (test.mp h)) am_refl)
  intro eq
  cases eq
  obtain ⟨s,h⟩ := hs_sign_total w sign b
  exact ⟨s,test.mpr h,h⟩

/-- An exponent passes the volume test if and only if it is read by
    the first curvature trace on either face. -/
theorem curvature_weight (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sign : Bool) (k : X) :
    (∃ s, RicciTensor Q e o f sign o o e e s ∧ hs_sign Q o sign k s) ↔
    (∃ s, AreaCompact Q e o f e e s ∧
      WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e s) := by
  obtain ⟨a,b,two,three,_,test,_⟩ := area_selection w pin
  exact (ricci_weight w pin two three sign k).trans (test k).symm

/-- Signed scalar traces cannot coincide on opposite faces, even at
    different regular points. The chart can be mixed. -/
theorem scalar_face (w : rw_marked Q e o f M D P) {other : Bool}
    (h : ScalarTensor Q e o f sign x y s) (g : ScalarTensor Q e o f other u v t) :
    SameRow Q s t ↔ sign = other := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := total e e
  obtain ⟨b,three⟩ := total a e
  obtain ⟨c,six⟩ := total b b
  have pa := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pb := ro_rise w pa.1 (ro_unit w) three
  have pc := ro_rise w pb.1 pb six
  have read {σ : Bool} {i j z : X} (sc : ScalarTensor Q e o f σ i j z) : hs_sign Q o σ c z := by
    obtain ⟨_,base⟩ := hs_total w σ am_unit am_unit i j
    have nd := fun h => (scalar_regular w).mp ⟨z,sc⟩ ((hs_zero w base).mp h)
    exact (scalar_tensor w base nd two three six).mp sc
  have cs := read h
  have ct := read g
  constructor
  · intro eq
    cases sign <;> cases other
    · rfl
    · exact False.elim (pc.2 ((an_fixed w cs).mp (am_trans ct (am_rev eq))))
    · exact False.elim (pc.2 ((an_fixed w ct).mp (am_trans cs eq)))
    · rfl
  intro eq
  cases eq
  exact hs_sign_unique w cs ct am_refl

/-- The trace coefficient and its isolation can be recovered before
    invoking the exact table solution. -/
theorem ricci_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f a b, Origin Q o ∧ IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧
      ∀ sign k, (∃ s, RicciTensor Q e o f sign o o e e s ∧ hs_sign Q o sign k s) ↔ k = b := by
  obtain ⟨e,⟨o,f,_,_,_,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := total e e
  obtain ⟨b,three⟩ := total a e
  exact ⟨e,o,f,a,b,ra_origin w,two,three,ricci_weight w pin two three⟩

#print axioms tangent_origin
#print axioms ricci_weight
#print axioms curvature_weight
#print axioms scalar_face
#print axioms ricci_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

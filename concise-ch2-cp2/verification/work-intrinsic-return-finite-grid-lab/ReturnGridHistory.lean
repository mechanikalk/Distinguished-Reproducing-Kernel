import ReturnGridComplete
import ReturnCubicLineSecond
import ReturnCubicGapComplex
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open Concise.FieldModel

theorem equivalent {X : Type} {P R : X → X → Prop} (b : Equivalent P R) :
    test P ↔ test R :=
  ⟨transfer (G:=Eq) (fun x => ⟨x,rfl⟩) (by rintro a u c d rfl rfl; exact b a u),
   transfer (G:=Eq) (fun x => ⟨x,rfl⟩) (by rintro a u c d rfl rfl; exact (b a u).symm)⟩

/-- On the complexified plane, occurrence of the finite diagram is
equivalent to the cubic equation on the ground line. -/
theorem ground (real : ∀ a : F, a† = a) :
    letI := Cplx.field real
    test (ClaudeModel.Q (F:=Cplx F)) ↔ ∃ t : F, t*t*t = 𝟙 + 𝟙 := by
  letI := Cplx.field real
  constructor
  · intro h
    obtain ⟨x,hx⟩ := sound h
    exact cb_complex_descent x _ (hx.trans (Cplx.ext rfl (add0 𝟘)))
  · rintro ⟨x,hx⟩
    exact complete (Cplx.ofReal x) (Cplx.ext rfl neg_zero) (cb_field_lift real x hx)

theorem small_history :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ ¬ cb_target K e ∧ ¬ test (Links K) := by
  obtain ⟨r,heat,asym⟩ := PolarLift.polar_model_total
  let l := Euclid.complexListing
  obtain ⟨S,v⟩ := cu_run r heat asym (l.prod l).encode (l.prod l).back
  have miss := cb_complex (cb_series cb_rational)
  refine ⟨_,_,_,_,_,_,S,v,?_,?_⟩
  · obtain ⟨d,add,no⟩ := cb_omission miss
    rintro ⟨x,y,w,sum,hit⟩
    have p := r.spine
    have sw := (p.incidence.projective_plus p.moves _ _ _).mp sum
    have eq := (Seed.moves p.incidence p.moves).single p.origin sw add
    exact no x y (eq ▸ hit)
  · intro h
    obtain ⟨x,hx⟩ := sound ((equivalent (ReflectionExamples.model_frame Euclid.Complex).2).mpr h)
    exact miss x hx

theorem history_field {B : Type} [Fld B] (real : ∀ a : B, a† = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = 𝟙 + 𝟙)
    (l : Listing B) :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ test (Links K) := by
  letI := Cplx.field real
  let cl : Listing (Cplx B) :=
    ⟨fun p => (l.prod l).encode (p.re,p.im),
     fun n => let p := (l.prod l).decode n; ⟨p.1,p.2⟩,
     fun p => congrArg (fun q : B × B => (Cplx.mk q.1 q.2 : Cplx B))
       ((l.prod l).back (p.re,p.im))⟩
  obtain ⟨r,g⟩ := ReflectionExamples.model_frame (Cplx B)
  obtain ⟨heat,asym⟩ := (PolarLift.polar_heat_lift r (PolarLift.polar_model_axis (Cplx B))).mpr
    ⟨(PolarLift.polar_lift_iff _).mpr (PhaseGrowth.complexification B real),
      cb_field_sign real sign⟩
  obtain ⟨S,v⟩ := cu_run r heat asym (cl.prod cl).encode (cl.prod cl).back
  have st : Start (Concise.ClaudeModel.Q : Pt (Cplx B) → Pt (Cplx B) → Prop) pe pf po :=
    model_start
  have exists_grid := (equivalent g).mp ((ground real).mpr root)
  obtain ⟨t,ht⟩ := root
  have d := cb_field_target _ (cb_field_lift real t ht)
  exact ⟨_,_,_,_,_,_,S,v,(cb_image_of r g st.1.spine).mpr ((cb_image_start st).mp d),exists_grid⟩

theorem large_history :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ test (Links K) := by
  let T := cu_series cu_floor
  exact @history_field T.Limit T.model (fun _ => rfl) cu_unconditional.2
    cu_unconditional.1 ⟨T.key,T.put,T.put_key⟩

#print axioms equivalent
#print axioms ground
#print axioms small_history
#print axioms history_field
#print axioms large_history
end Concise.FiniteGrid

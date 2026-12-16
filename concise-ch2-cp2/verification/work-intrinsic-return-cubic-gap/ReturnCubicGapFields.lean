import ReturnCubicGapImage


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis
open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel

variable {F : Type} [Fld F]

/-- A fixed complex value is on the ground line. The sign test there
    gives a represented norm for it or for its negative. -/
theorem cb_field_sign (real : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ b, b*b=a) ∨ (∃ b, b*b= -a)) :
    letI := Cplx.field real
    ∀ x : Cplx F, x† = x → SectionBalance.Cone x ∨ SectionBalance.Cone (-x) := by
  letI := Cplx.field real
  rintro ⟨a,b⟩ h
  have nb : -b=b := congrArg Cplx.im h
  have z : b+b = Fld.zero := (congrArg (fun t => b+t) nb.symm).trans (addN b)
  have bz := (Cplx.sum_zero real b b (by rw [← mulD,z,mul_zero])).1
  subst b
  rcases sign a with ⟨u,eq⟩ | ⟨u,eq⟩
  · refine .inl ⟨Cplx.ofReal u,?_⟩
    apply (Cplx.norm_eq _).trans
    apply congrArg Cplx.ofReal
    change u*u + Fld.zero * Fld.zero = a
    rw [mul_zero,add0,eq]
  refine .inr ⟨Cplx.ofReal u,?_⟩
  apply (Cplx.norm_eq _).trans
  apply Cplx.ext
  · change u*u + Fld.zero * Fld.zero = -a
    rw [mul_zero,add0,eq]
  exact neg_zero.symm

/-- Every complexification of such a line satisfies the marked return
    law, independently of which cubic equations have solutions. -/
theorem cb_field_law (real : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ b, b*b=a) ∨ (∃ b, b*b= -a)) :
    letI := Cplx.field real
    rf_law (Concise.ClaudeModel.Q : Pt (Cplx F) → Pt (Cplx F) → Prop) pe po := by
  letI := Cplx.field real
  let I := (Concise.ClaudeModel.Q : Pt (Cplx F) → Pt (Cplx F) → Prop)
  have st : Start I pe pf po := model_start
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame (Cplx F)
  have joint := (PositiveExamples.positive_classification r
    (PolarLift.polar_model_axis (Cplx F))).mpr
      ⟨PhaseGrowth.complexification F real,cb_field_sign real sign⟩
  have rep : rl_round I pe po :=
    (bn_move_round eq _ _).mpr ((rl_history r).mpr ((script_sign_history_iff r).mpr joint))
  obtain ⟨thin,base⟩ := ir_relax.mp (sc_base_of st)
  obtain ⟨M,h⟩ := ex_marked.mpr ⟨base,sc_cycle_of st rep⟩
  exact rf_old.mpr ⟨thin,M,gr_exact.mpr h⟩

/-- On the concrete plane a cube root of two yields a compact entry
    equal to the doubled unit recovered by incidence. -/
theorem cb_field_target (x : F) (h : x*x*x = Fld.one + Fld.one) :
    cb_target (Dual (Concise.ClaudeModel.Q : Pt F → Pt F → Prop) pe true) pe := by
  apply (cb_image_start (show Start (Concise.ClaudeModel.Q : Pt F → Pt F → Prop)
    pe pf po from model_start)).mpr
  refine ⟨_,_,_,model_times x x,model_times (x*x) x,?_⟩
  rw [h]
  exact model_plus Fld.one Fld.one

/-- A ground cube root is also a root after complexification. -/
theorem cb_field_lift (real : ∀ a : F, a† = a)
    (x : F) (h : x*x*x = Fld.one + Fld.one) :
    letI := Cplx.field real
    Cplx.ofReal x * Cplx.ofReal x * Cplx.ofReal x = Fld.one + Fld.one := by
  letI := Cplx.field real
  change Cplx.times (Cplx.times (Cplx.ofReal x) (Cplx.ofReal x)) (Cplx.ofReal x) =
    Cplx.plus (Cplx.ofReal Fld.one) (Cplx.ofReal Fld.one)
  apply Cplx.ext <;> dsimp only [Cplx.times,Cplx.plus,Cplx.ofReal]
  · exact Eq.trans (by fring) h
  fring

theorem cb_fields (real : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : F, x*x*x = Fld.one + Fld.one) :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rf_solution Q e K L ∧ cb_target K e := by
  letI := Cplx.field real
  obtain ⟨x,h⟩ := root
  exact ⟨_,_,_,_,_,tn_direct (cb_field_law real sign),
    cb_field_target (Cplx.ofReal x) (cb_field_lift real x h)⟩

#print axioms cb_field_sign
#print axioms cb_field_law
#print axioms cb_field_target
#print axioms cb_field_lift
#print axioms cb_fields
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

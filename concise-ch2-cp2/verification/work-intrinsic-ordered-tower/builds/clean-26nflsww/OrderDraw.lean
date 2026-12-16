import OrderDrawDigits
import OrderApprox

/- A single paired run visits each requested axial point. The same
   two signed meshes provide the finite expression and the error
   estimate at every mark. No sequence of witnesses is selected. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Mesh

open NativeIncidencePlane (Numeral)
open NativeIncidenceDiagram (GaussianCode PointEncoded IntegerReading)
variable {F : Type} [Fld F]

open ExtensionTest (refined)
open Flow (Ball)

theorem refined_positive (n : Nat) : 0 < refined n := by
  let twice := fun k : Nat => k.succ + k
  let z := twice (twice (twice (twice n)))
  exact Nat.lt_of_lt_of_le (Nat.succ_pos z) (Nat.le_add_right _ z)

theorem all_hits (fix : ∀ x : F, x†=x)
    (dec : ∀ x : F, Decidable (Square x)) (total : ∀ x : F, Square x ∨ Square (-x))
    (bound : ∀ x : F, ∃ n, Square (count F n + -x)) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
      ∀ x, Radial P pe x → ∃ U, PairedRun P pe pf U ∧ Intersects P pe U x := by
  letI := Cplx.field fix
  intro P eq x rx
  have d := model_tests (Cplx F)
  have dp := move_tests d eq
  have twin := gap_twin d eq (model_twin (Cplx F))
  have m₀ := twin_mobile dp twin
  have gen := ray_generator eq (Cplx.i F) (Cplx.i_sq fix) (Cplx.i_conj fix)
  have turn := (generator_iff m₀).mp gen
  have m := on_turn m₀ turn
  have h := dp.1.geometry
  have basic : Basis.Basic P pe pf (Cplx.i F,𝟘) :=
    ⟨turn.panel,Polar.no_return h.spine h.anchor,turn.turn⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (model_axis_iff _).mp ((eq.radial pe x).mpr rx)
  obtain ⟨p,q,u,v,mesh⟩ := mesh_pair fix dec total bound a b
  let C : Nat → GaussianCode := fun n =>
    ⟨p (refined n),q (refined n),refined n⟩
  let sample : Nat → Pt (Cplx F) := fun n =>
    (Cplx.mk (u (refined n)) (v (refined n)),𝟘)
  have values : Realizes P pe pf (Cplx.i F,𝟘) C sample := by
    intro n
    obtain ⟨hu,hv,_⟩ := mesh (refined n) (refined_positive n)
    exact draw_gaussian fix hu hv P eq basic
  apply RealAxis.approx_run basic dp m gen twin rx values
  intro n j r num rad
  have key := (Axis.numeral_iff basic.frame num (draw_count fix (refined n) P eq)).mpr rfl
  subst j
  have mark := (Basis.mark_iff_numeral basic _).mpr ⟨_,num⟩
  have radius := radius_unique m mark rad (draw_radius fix (refined n) P eq)
  obtain ⟨_,_,w,gap⟩ := mesh (refined n) (refined_positive n)
  rw [radius]
  exact pair_ball fix _ _ _ _ w _ gap P eq

#print axioms refined_positive
#print axioms all_hits
end Mesh
end Concise.FieldModel

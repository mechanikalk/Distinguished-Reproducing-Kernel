import ReturnGridHistory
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
open Joint Direction Generation Continuity AreaLaw Probes
open Concise.FieldModel

/-- For the actual compact comparisons, recognition of a doubled unit is
equivalent to one scalar equation. The comparison supplies the cubic
root, even when its two inputs are not on the distinguished axis. -/
theorem image :
    let K := Entries (compactPoint (F:=F))
    cb_target K pe ↔ ∃ t : F, t*t*t=𝟙+𝟙 := by
  intro K
  obtain ⟨r,g⟩ := ReflectionExamples.model_frame F
  constructor
  · rintro ⟨x,y,w,sum,hit⟩
    have p := r.spine
    have sw := (p.incidence.projective_plus p.moves _ _ _).mp sum
    have add := Mesh.ray_plus g Fld.one Fld.one
    have eq := (Seed.moves p.incidence p.moves).single p.origin sw add
    refine ⟨𝟙 + ClaudeModel.h x y,?_⟩
    exact congrArg (fun z : Pt F => z.1) (Eq.trans hit eq)
  · rintro ⟨t,ht⟩
    have st : Start (ClaudeModel.Q : Pt F → Pt F → Prop) pe pf po := model_start
    exact (cb_image_of r g st.1.spine).mpr ((cb_image_start st).mp (cb_field_target t ht))

/-- On any complexification, the global compact image question is the
existential diagram in the unmarked binary incidence alone. -/
theorem image_iff (real : ∀ a : F, a† = a) :
    letI := Cplx.field real
    let K := Entries (compactPoint (F:=Cplx F))
    test (Links K) ↔ cb_target K pe := by
  letI := Cplx.field real
  intro K
  have e := (ReflectionExamples.model_frame (Cplx F)).2
  apply (equivalent e).symm.trans
  apply Iff.trans _ (image (F:=Cplx F)).symm
  constructor
  · exact sound
  · rintro ⟨x,hx⟩
    exact (ground real).mpr (cb_complex_descent x _ (hx.trans (Cplx.ext rfl (add0 𝟘))))

#print axioms image
#print axioms image_iff
end Concise.FiniteGrid

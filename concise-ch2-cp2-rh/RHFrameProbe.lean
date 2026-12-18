import RHFrameLocal
import RHFrameEvidence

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


/-- Only one orientation-sensitive measurement is examined. The same
    positive probe must meet its two paths for each admissible pair. -/
def FrameProbe (Q : X → X → Prop) (e : X) :=
  ∃ t H J, pmv_pair Q H J ∧ Chain H Q e t ∧ ¬ Chain H Q t e ∧ sgl_match Q e t

/-- The geometrical part supplies the asymmetric cell before
    the cyclic test is imposed. -/
theorem frame_detect (fr : sgl_frame Q e o M) :
    ∃ t H J, pmv_pair Q H J ∧ Chain H Q e t ∧ ¬ Chain H Q t e := by
  obtain ⟨t,ne,_⟩ := sgl_choose fr
  obtain ⟨H,J,p,hit⟩ := sgl_live fr ne
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  exact ⟨t,H,J,p,hit,fun rev => ne ((ent_value base p hit).mpr rev)⟩

theorem frame_probe_iff (fr : sgl_frame Q e o M) :
    FrameProbe Q e ↔ Concise.ContactInput.datum Q := by
  constructor
  · rintro ⟨t,H,J,p,hit,off,match'⟩
    have ne : ¬ ent_same Q e t t e := fun eq => off ((eq H J p).mp hit)
    exact (sgl_one fr ne).mpr match'
  intro datum
  obtain ⟨t,H,J,p,hit,off⟩ := frame_detect fr
  have ne : ¬ ent_same Q e t t e := fun eq => off ((eq H J p).mp hit)
  exact ⟨t,H,J,p,hit,off,(sgl_one fr ne).mp datum⟩

theorem frame_probe_all (fr : sgl_frame Q e o M) (check : FrameProbe Q e) :
    ∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v → ent_same Q x y u v := by
  obtain ⟨t,H,J,p,hit,off,match'⟩ := check
  have ne : ¬ ent_same Q e t t e := fun eq => off ((eq H J p).mp hit)
  exact fun _ _ pair _ _ _ _ => sgl_every fr ne match' pair

/-- Once the geometry is given, exact return on the selected row
    and exact simultaneous return on every cell are equivalent. -/
theorem frame_row_iff (fr : sgl_frame Q e o M) :
    (∀ A, pmv_pair Q A A → sgl_row Q e A) ↔ FrameProbe Q e := by
  constructor
  · intro row
    exact (frame_probe_iff fr).mpr (sgl_literal.mpr ⟨e,o,M,fr,row⟩)
  exact fun check A pair => frame_probe_all fr check A A pair e

#print axioms FrameProbe
#print axioms frame_detect
#print axioms frame_probe_iff
#print axioms frame_probe_all
#print axioms frame_row_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

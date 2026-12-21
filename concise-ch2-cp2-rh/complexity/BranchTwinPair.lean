import BranchTwinThree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Any two distinct positive columns of a joint row also fit a
    different joint row. The third positive column is essential. -/
theorem branch_twin_pair (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ x t u, gate x t → gate x u → ¬ SameRow gate t u →
      ∃ y, gate y t ∧ gate y u ∧ ¬ SameRow gate x y := by
  intro gate
  intro x t u xt xu apart
  obtain ⟨a,ta,xa⟩ := branch_twin_align w ee face x t xt
  obtain ⟨b,ub,xb⟩ := branch_twin_align w ee face x u xu
  have cross : ¬ Contact.A Q a b := by
    rintro (same|none)
    · have ba := (branch_twin_rows w ee face b a).mpr (.inl same)
      exact apart (fun j => (ta j).trans ((ba j).symm.trans (ub j).symm))
    exact none ⟨x,w.1 _ _ xa,w.1 _ _ xb⟩
  have p := (an_map w).1
  obtain ⟨c,bc⟩ := p.1.1 b
  have other : ¬ Contact.A Q a c := fun h =>
    cross (frame_direction.mpr ((p.1.2.2 bc a).mpr (frame_direction.mp h)))
  obtain ⟨y,ay,cy,_⟩ := branch_single w ee a c other
  have byFace := ((face b c).mp bc y).mpr cy
  refine ⟨y,(branch_twin_symmetry w face t y).1 ((ta y).mpr (.inl ay)),
    (branch_twin_symmetry w face u y).1 ((ub y).mpr (.inr byFace)),?_⟩
  intro same
  rcases (branch_twin_rows w ee face x y).mp same with eq|neg
  · exact branch_twin_apart w ee face b y (w.1 _ _ ((eq b).mp xb)) byFace
  exact branch_twin_apart w ee face x a xa (((face x y).mp neg a).mpr (w.1 _ _ ay))

#print axioms branch_twin_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

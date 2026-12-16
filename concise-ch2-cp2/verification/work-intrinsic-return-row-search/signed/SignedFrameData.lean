import InterLive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- A symmetry of the contact relation taking every point to a
    direction with no contacts along the original radial line. -/
def hs_perp_motion (Q R : X → X → Prop) :=
  Bridge Q Q R ∧ ∀ x u, R x u → ∀ y, Aligned Q y x → ¬ Q y u

/-- Any class containing the mark and stable under crossing a pair in
    either direction covers the live axis. The split retains explicit
    evidence of blankness in the other case. -/
def hs_axis_closure (Q : X → X → Prop) (e : X) :=
  ∀ S : X → Prop, S e →
    (∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y) →
      ∀ a, Aligned Q e a → Origin Q a ∨ S a

/-- A simultaneous test on one contact relation. The turn and slide
    share the same frame. No scalar operation, repeated motion or separating pair is supplied. -/
def hs_frame_base (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (Q e e ∨ ∃ n, N n o ∧ Q n e) ∧
  hs_perp_motion Q R ∧ R f e ∧ Slide Q f N ∧ N o e ∧
  (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
  ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a

/-- Keep the geometric frame and the reachability test distinct. -/
def hs_frame_input (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop) :=
  hs_frame_base Q e o f R N ∧ hs_axis_closure Q e

/-- Both sections through a position come from the original incidence.
    No pair on one radial line can be occupied. Neither an axis nor
    the value of a nonzero comparison is specified. -/
def hs_sections (Q R : X → X → Prop) :=
  (∀ y, ∃ t, ∀ x, R x y ↔ Q x t) ∧
  (∀ x, ∃ t, ∀ y, R x y ↔ Q y t) ∧
  ∀ x y, Aligned Q x y → ¬ R x y

/-- The order of two paired motions is invisible in every row.
    Both the geometric frame and the original start test supply this fact. -/
def hs_pair_order (Q : X → X → Prop) :=
  ∀ {H G A B : X → X → Prop} {x a b c d : X},
    sc_pair Q H G → sc_pair Q A B → H x a → A a b → A x c → H c d → SameRow Q b d

/-- Pull Q through a perpendicular symmetry in one slot. A single
    contact witnesses nonemptiness, without any marked chart. -/
theorem hs_alt_sections (sym : ∀ x y, Q x y → Q y x) (hit : Q e k) (h : hs_perp_motion Q R) :
    ∃ S, hs_sections Q S ∧ (∃ i j, S i j) ∧
      (∀ {y v}, R y v → ∀ x, S x y ↔ Q x v) ∧
      (∀ {x u}, R x u → ∀ y, S u y ↔ Q x y) := by
  let S := fun x y => ∃ v, R y v ∧ Q x v
  have col : ∀ {y v}, R y v → ∀ x, S x y ↔ Q x v := by
    intro y v yv x
    obtain ⟨a,ax⟩ := h.1.right x
    exact ⟨fun ⟨b,yb,xb⟩ => (h.1.edge ax yv).mp ((h.1.edge ax yb).mpr xb),
      fun xv => ⟨v,yv,xv⟩⟩
  have row : ∀ {x u}, R x u → ∀ y, S u y ↔ Q x y := by
    intro x u xu y
    obtain ⟨v,yv⟩ := h.1.left y
    exact (col yv u).trans (h.1.edge xu yv).symm
  refine ⟨S,⟨?_,?_,?_⟩,?_,col,row⟩
  · intro y
    obtain ⟨v,yv⟩ := h.1.left y
    exact ⟨v,col yv⟩
  · intro u
    obtain ⟨x,xu⟩ := h.1.right u
    exact ⟨x,fun y => (row xu y).trans ⟨sym x y,sym y x⟩⟩
  · rintro x y line ⟨v,yv,xv⟩
    exact h.2 y v yv x line xv
  obtain ⟨u,eu⟩ := h.1.left e
  exact ⟨u,k,(row eu k).mpr hit⟩

#print axioms hs_perp_motion
#print axioms hs_axis_closure
#print axioms hs_frame_base
#print axioms hs_frame_input
#print axioms hs_sections
#print axioms hs_pair_order
#print axioms hs_alt_sections
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

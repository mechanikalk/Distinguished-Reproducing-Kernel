import BJChoice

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
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H R S T U V W Y Z : X}
variable {J : X → X → Prop}

/-- A line reading is determined everywhere by its two live
    answers. If it accepts the anchor, one answer suffices. -/
def BJControl (Q : X → X → Prop) (e o n q c W j : X) : Prop :=
  ∀ J, BJRule Q e o n c J →
    BJVertical Q e o c J ∧ (J W o ↔ (J e q ↔ J n j)) ∧
    (∀ H, BJRule Q e o n c H → (J e q ↔ H e q) → (J n j ↔ H n j) →
      ∀ x U, BJPoint Q e o c x U → (J x U ↔ H x U)) ∧
    (J W o → ∀ x U, BJPoint Q e o c x U → (J x U ↔ BFEven Q e o n c W x U ∨ J e q)) ∧
    (J W o → (∃ y V, BJPoint Q e o c y V ∧ ¬ J y V) →
      ∀ x U, BJPoint Q e o c x U → (J x U ↔ BFEven Q e o n c W x U))

theorem bj_control (w : rw_marked Q e o f M D P)
    (all : BFExact Q e o K L i p n q c W j k a)
    (Wpt : BJPoint Q e o c W o) (ept : BJPoint Q e o c e q) (npt : BJPoint Q e o c n j)
    (ref : BJThird Q e o n e q n j W) (reach : BJReach Q e o n c) :
    BJControl Q e o n q c W j := by
  have move : ∀ {J : X → X → Prop}, BJRule Q e o n c J →
      ∀ {x U y V}, BJPoint Q e o c x U → BJPoint Q e o c y V →
      BSAgree Q e o a x y → (J x U ↔ J y V) :=
    fun law _ _ _ _ pt other agree => bj_equal w npt.1 law (bj_vertical w reach law)
      pt other ((bj_compare all pt other).1.mp agree)
  intro J law
  have base := law e q n j W o ept npt Wpt ref
  have short : J W o → ∀ x U, BJPoint Q e o c x U →
      (J x U ↔ BFEven Q e o n c W x U ∨ J e q) := by
    intro jw x U pt
    obtain ⟨⟨T,tr⟩,tests⟩ := all.2.2.2.1 x U pt.1 pt.2.1 pt.2.2
    obtain ⟨cover,tab⟩ := tests T tr
    rcases cover with ⟨_,hit|xn⟩|⟨_,xw|xe⟩
    · exact ⟨fun _ => .inl (.inl hit),fun _ => bj_neutral law pt hit⟩
    · have out := (move law pt npt xn).trans (base.mp jw).symm
      exact ⟨fun h => .inr (out.mp h),fun h =>
        out.mpr (h.resolve_left (tab.2.1.mp xn).2)⟩
    · exact ⟨fun _ => .inl (tab.2.2.1.mp xw).2,fun _ => (move law pt Wpt xw).mpr jw⟩
    have out := move law pt ept xe
    exact ⟨fun h => .inr (out.mp h),fun h =>
      out.mpr (h.resolve_left (tab.2.2.2.mp xe).2)⟩
  refine ⟨bj_vertical w reach law,base,?_,short,?_⟩
  · intro H other left right x U pt
    have anchor := other e q n j W o ept npt Wpt ref
    have same := base.trans (Iff.trans ⟨fun h => left.symm.trans (h.trans right),
      fun h => left.trans (h.trans right.symm)⟩ anchor.symm)
    obtain ⟨⟨T,tr⟩,tests⟩ := all.2.2.2.1 x U pt.1 pt.2.1 pt.2.2
    rcases (tests T tr).1 with ⟨_,hit|xn⟩|⟨_,xw|xe⟩
    · exact ⟨fun _ => bj_neutral other pt hit,fun _ => bj_neutral law pt hit⟩
    · exact (move law pt npt xn).trans (right.trans (move other pt npt xn).symm)
    · exact (move law pt Wpt xw).trans (same.trans (move other pt Wpt xw).symm)
    exact (move law pt ept xe).trans (left.trans (move other pt ept xe).symm)
  rintro jw ⟨y,V,onY,no⟩ x U pt
  have ne := fun je => no ((short jw y V onY).mpr (.inr je))
  exact (short jw x U pt).trans ⟨fun h => h.resolve_right ne,fun h => .inl h⟩

#print axioms BJControl
#print axioms bj_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

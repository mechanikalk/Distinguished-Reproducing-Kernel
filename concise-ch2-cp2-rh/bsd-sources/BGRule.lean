import BGClosed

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

variable {A₀ : X → Prop} {J₀ : X → X → Prop}

/-- Test only lines with all three points on the indicated side.
    The rule sees no point off that side, even as a reference point. -/
def BGRule (Q : X → X → Prop) (e o n c : X) (A : X → Prop) (J : X → X → Prop) : Prop :=
  ∀ x U y V z Z, BJPoint Q e o c x U → BJPoint Q e o c y V → BJPoint Q e o c z Z →
    A x → A y → A z → BJThird Q e o n x U y V z → (J z Z ↔ (J x U ↔ J y V))

/-- One independent answer. There is a positive and a negative test
    for contact. Every reading on this side is fixed by its value at
    the negative test, even if no reading elsewhere is supplied. -/
def BGOne (Q : X → X → Prop) (e o n j c : X) (A : X → Prop) : Prop :=
  BJPoint Q e o c n j ∧ A n ∧ ¬ BPFromContact Q e o c n ∧
  (∃ x U, BJPoint Q e o c x U ∧ A x ∧ BPFromContact Q e o c x) ∧
  BGRule Q e o n c A (fun x _ => BPFromContact Q e o c x) ∧
  BGRule Q e o n c A (fun _ _ => SameRow Q n n) ∧
  ∀ J, BGRule Q e o n c A J → ∀ x U, BJPoint Q e o c x U → A x →
    (J x U ↔ BPFromContact Q e o c x ∨ J n j)

/-- The two inputs to a tangent agree. Every reading accepts its
    output provided the source itself is on the tested side. -/
theorem bg_yes (rule : BGRule Q e o n c A₀ J₀)
    (src : BGSource Q e o c x U z) (ax : A₀ x)
    (pt : BJPoint Q e o c z Z) (az : A₀ z) : J₀ z Z :=
  (rule x U x U z Z src.1 src.1 pt ax ax az (bg_third src)).mpr ⟨fun h => h,fun h => h⟩

theorem bg_test (all : BFExact Q e o K L i p n q c W j k a)
    (side : ∀ x U, BJPoint Q e o c x U → (A₀ x ↔ BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W)) :
    BGRule Q e o n c A₀ (fun x _ => BPFromContact Q e o c x) := by
  have eq : ∀ {x U}, BJPoint Q e o c x U → A₀ x →
      (BPFromContact Q e o c x ↔ BFEven Q e o n c W x U) :=
    fun pt ax => (bj_bits all pt).2.2.trans
      ⟨fun h => h.2,fun h => ⟨(side _ _ pt).mp ax,h⟩⟩
  intro x U y V z Z pt other out ax ay az line
  exact (eq out az).trans ((even x U y V z Z pt other out line).trans
    ⟨fun h => (eq pt ax).trans (h.trans (eq other ay).symm),
     fun h => (eq pt ax).symm.trans (h.trans (eq other ay))⟩)

#print axioms BGRule
#print axioms BGOne
#print axioms bg_yes
#print axioms bg_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

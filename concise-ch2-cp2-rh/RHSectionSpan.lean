import RHBoundLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R F G H J : X → X → Prop}
variable {K : X → X → X → Prop} {B : X → Prop} {e o a t u : X}

/-- Section content is a graph of the evaluation variable and output.
    Keep the coefficient fixed as the variable changes. -/
def SectionScale (Q : X → X → Prop) (e o a : X) (F : X → X → Prop) (x z : X) :=
  ∃ b, F x b ∧ am_mul Q e o a b z

def SectionAdd (Q F G : X → X → Prop) (x z : X) :=
  ∃ b c, F x b ∧ G x c ∧ IntrinsicSum Q b c z

/-- The algebraic span is the least family containing the columns,
    closed under scalar multiples, addition and equal readings. -/
def SectionSpan (Q : X → X → Prop) (e o : X) (B : X → Prop) (K : X → X → X → Prop) (F : X → X → Prop) :=
  ∀ S : (X → X → Prop) → Prop,
    (∀ t, B t → S (fun x z => B x ∧ K x t z)) →
    (∀ a G, Aligned Q e a → S G → S (SectionScale Q e o a G)) →
    (∀ G H, S G → S H → S (SectionAdd Q G H)) →
    (∀ G H, S G → Equivalent G H → S H) → S F

/-- The ambient action also respects the domain of evaluation. -/
def KeepsDomain (B : X → Prop) (R : X → X → Prop) :=
  ∀ {x y}, R x y → (B x ↔ B y)

/-- Each output label at the old point must recur at the moved point. -/
def SectionMove (R F G : X → X → Prop) :=
  ∀ {x y}, R x y → ∀ z, F x z ↔ G y z

/-- Evaluate at the inverse image, without choosing a name for it. -/
def SectionPull (R F : X → X → Prop) (y z : X) := ∃ x, R x y ∧ F x z

theorem section_column (act : TableAction K R) (dom : KeepsDomain B R) (tu : R t u) :
    SectionMove R (fun x z => B x ∧ K x t z) (fun y z => B y ∧ K y u z) := by
  intro x y xy z
  exact ⟨fun h => ⟨(dom xy).mp h.1,(act.compares xy tu z).mp h.2⟩,
    fun h => ⟨(dom xy).mpr h.1,(act.compares xy tu z).mpr h.2⟩⟩

theorem section_scale (m : SectionMove R F G) :
    SectionMove R (SectionScale Q e o a F) (SectionScale Q e o a G) := by
  intro x y xy z
  exact ⟨by rintro ⟨b,fb,ab⟩; exact ⟨b,(m xy b).mp fb,ab⟩,
    by rintro ⟨b,gb,ab⟩; exact ⟨b,(m xy b).mpr gb,ab⟩⟩

theorem section_add (m : SectionMove R F G) (n : SectionMove R H J) :
    SectionMove R (SectionAdd Q F H) (SectionAdd Q G J) := by
  intro x y xy z
  exact ⟨by rintro ⟨b,c,fb,hc,bc⟩; exact ⟨b,c,(m xy b).mp fb,(n xy c).mp hc,bc⟩,
    by rintro ⟨b,c,gb,jc,bc⟩; exact ⟨b,c,(m xy b).mpr gb,(n xy c).mpr jc,bc⟩⟩

/-- Moving the section labels suffices. The coefficient and the sum
    operations never require inverse choices. -/
theorem section_image (act : TableAction K R) (dom : KeepsDomain B R)
    (f : SectionSpan Q e o B K F) :
    ∃ G, SectionSpan Q e o B K G ∧ SectionMove R F G := by
  refine f (fun H => ∃ J, SectionSpan Q e o B K J ∧ SectionMove R H J) ?_ ?_ ?_ ?_
  · intro t bt
    obtain ⟨u,tu⟩ := act.total t
    exact ⟨fun y z => B y ∧ K y u z,fun _ col _ _ _ => col u ((dom tu).mp bt),
      section_column (B:=B) act dom tu⟩
  · rintro a H ra ⟨G,g,m⟩
    exact ⟨SectionScale Q e o a G,fun _ col mul add eq =>
      mul a G ra (g _ col mul add eq),section_scale (R:=R) (F:=H) (G:=G) m⟩
  · rintro H J ⟨A,h,m⟩ ⟨C,j,n⟩
    exact ⟨SectionAdd Q A C,fun _ col mul add eq =>
      add A C (h _ col mul add eq) (j _ col mul add eq),section_add (R:=R) (F:=H) (G:=A) (H:=J) (J:=C) m n⟩
  rintro H J ⟨G,g,m⟩ same
  refine ⟨G,g,?_⟩
  intro x y xy z
  exact (same x z).symm.trans (m xy z)

/-- An onto action identifies every transported graph with the same
    pullback, even when the input has several finite presentations. -/
theorem section_graph (act : TableAction K R) (m : SectionMove R F G) :
    Equivalent G (SectionPull R F) := by
  intro y z
  obtain ⟨x,xy⟩ := act.onto y
  exact ⟨fun g => ⟨x,xy,(m xy z).mpr g⟩,by rintro ⟨_,wy,h⟩; exact (m wy z).mp h⟩

theorem section_pull (act : TableAction K R) (dom : KeepsDomain B R)
    (f : SectionSpan Q e o B K F) :
    SectionSpan Q e o B K (SectionPull R F) ∧ SectionMove R F (SectionPull R F) ∧
      ∀ G, SectionMove R F G ↔ Equivalent G (SectionPull R F) := by
  obtain ⟨H,h,m⟩ := section_image act dom f
  have same := section_graph act m
  have move : SectionMove R F (SectionPull R F) := by
    intro x y xy z
    exact (m xy z).trans (same y z)
  refine ⟨fun _ col mul add eq => eq H _ (h _ col mul add eq) same,move,?_⟩
  intro G
  refine ⟨section_graph act,?_⟩
  intro g x y xy z
  exact (move xy z).trans (g y z).symm

theorem section_return (act : TableAction K R) (dom : KeepsDomain B R)
    (f : SectionSpan Q e o B K F) :
    Equivalent (SectionPull (Reverse R) (SectionPull R F)) F := by
  have back : SectionMove (Reverse R) (SectionPull R F) F := by
    intro y x yx z
    exact ((section_pull act dom f).2.1 yx z).symm
  exact fun x z => (section_graph (hs_action_reverse act) back x z).symm

#print axioms SectionScale
#print axioms SectionAdd
#print axioms SectionSpan
#print axioms KeepsDomain
#print axioms SectionMove
#print axioms SectionPull
#print axioms section_column
#print axioms section_scale
#print axioms section_add
#print axioms section_image
#print axioms section_graph
#print axioms section_pull
#print axioms section_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHFrameEvent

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
variable {R S T : X → X → Prop}

variable {ι : Type} {F G : ι → X → X → Prop}
variable {B : X → Prop} {W : X → X → X → Prop}
variable {A : (X × (ι → X → X → Prop)) → (X × (ι → X → X → Prop)) → Prop}

theorem history_pull (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : ∀ S, TableAction K S ↔ TableAction W S) (dom : KeepsDomain B R)
    (path : JointPower R (FrameEvent Q e o f d W) T A)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (valid : ∀ j, SectionSpan Q e o B W (F j)) :
    ∃ x, T u x ∧ ap_value Q e o x x e ∧
      (∀ j, SectionSpan Q e o B W (SectionPull T (F j))) ∧
      A (u,F) (x,fun j => SectionPull T (F j)) ∧
      ∀ y G, A (u,F) (y,G) ↔ SameRow Q y x ∧ ∀ j, Equivalent (G j) (SectionPull T (F j)) := by
  have act := (same R).mp r.1
  obtain ⟨a,b⟩ := power_action act dom path
  obtain ⟨x,ux⟩ := a.total u
  have t := (same T).mpr a
  obtain ⟨keep,one,_⟩ := hs_action_linear w k' l' t
  have pull := fun j => section_pull a b (valid j)
  have read := fun y G => history_iff (x:=y) (G:=G) w k' l' act dom same path s r valid
  refine ⟨x,ux,keep ux ux s.1.2.1,fun j => (pull j).1,
    (read _ _).mpr ⟨ux,fun j => (pull j).2.1⟩,?_⟩
  intro y G
  refine (read y G).trans ⟨fun h => ⟨one h.1 ux,fun j => ((pull j).2.2 _).mp (h.2 j)⟩,?_⟩
  rintro ⟨yx,m⟩
  exact ⟨t.respects am_refl ((hs_point_rows w k' l' x y).2.mp (am_rev yx)) ux,
    fun j => ((pull j).2.2 _).mpr (m j)⟩

/-- Four transitions in the original rule, with three intermediate
    states existentially quantified. -/
def FourEvents {α : Type} (E : α → α → Prop) := Chain E (Chain E (Chain E E))

theorem four_power {α β : Type} (J : α → α → Prop) (E : β → β → Prop) :
    JointPower J E (FourEvents J) (FourEvents E) :=
  fun _ one step => step _ _ (step _ _ (step _ _ one))

theorem four_rows (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R) :
    Equivalent (FourEvents R) (SameRow Q) := by
  intro x y
  constructor
  · rintro ⟨a,xa,b,ab,c,bc,cy⟩
    exact (frame_four w k' l' s r xa ab bc cy).1
  intro xy
  obtain ⟨a,xa⟩ := r.1.total x
  obtain ⟨b,ab⟩ := r.1.total a
  obtain ⟨c,bc⟩ := r.1.total b
  obtain ⟨z,cz⟩ := r.1.total c
  have zy := am_trans (am_rev (frame_four w k' l' s r xa ab bc cz).1) xy
  exact ⟨a,xa,b,ab,c,bc,r.1.respects am_refl ((hs_point_rows w k' l' z y).2.mp zy) cz⟩

/-- The initial anchor and each section are restored, with equality
    on rows and on all section evaluations, respectively. -/
theorem history_four (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : ∀ S, TableAction K S ↔ TableAction W S) (dom : KeepsDomain B R)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (valid : ∀ j, SectionSpan Q e o B W (F j)) :
    FourEvents (FrameEvent Q e o f d W) (u,F) (x,G) ↔
      SameRow Q u x ∧ ∀ j, Equivalent (F j) (G j) := by
  have act := (same R).mp r.1
  have rows := four_rows w k' l' s r
  have path := four_power R (FrameEvent Q e o f d W (ι:=ι))
  obtain ⟨a,b⟩ := power_action act dom path
  refine (history_iff w k' l' act dom same path s r valid).trans ⟨?_,?_⟩
  · rintro ⟨h,m⟩
    exact ⟨(rows u x).mp h,fun j y => m j ((rows y y).mpr am_refl)⟩
  rintro ⟨h,m⟩
  refine ⟨(rows u x).mpr h,?_⟩
  intro j y z yz t
  obtain ⟨_,read,_⟩ := section_pull a b (valid j)
  exact (read yz t).trans (((read ((rows z z).mpr am_refl) t).symm).trans (m j z t))

#print axioms history_pull
#print axioms FourEvents
#print axioms four_power
#print axioms four_rows
#print axioms history_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

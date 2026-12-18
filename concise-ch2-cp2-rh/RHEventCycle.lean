import RHFrameHistory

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

theorem event_closed (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : ∀ S, TableAction K S ↔ TableAction W S) (dom : KeepsDomain B R)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (valid : ∀ j, SectionSpan Q e o B W (F j)) (step : FrameEvent Q e o f d W (u,F) (x,G)) :
    R u x ∧ CarriedFrame Q e o f d x u ∧ FrameTurn Q o K x u R ∧
      ∀ j, SectionSpan Q e o B W (G j) := by
  obtain ⟨ux,m⟩ := (event_iff w k' l' s r).mp ((event_same same _ _).mpr step)
  obtain ⟨t,a,_⟩ := turn_regenerate w k' l' s r ux
  refine ⟨ux,t,a,?_⟩
  intro j
  obtain ⟨span,_,uniq⟩ := section_pull ((same R).mp r.1) dom (valid j)
  exact fun _ col mul add eq => eq _ _ (span _ col mul add eq)
    (fun l z => ((uniq _).mp (m j) l z).symm)

/-- A predecessor is produced by three events. Every intermediate
    state is admitted. The anchor has no earlier return. -/
theorem event_cycle (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : ∀ S, TableAction K S ↔ TableAction W S) (dom : KeepsDomain B R)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (valid : ∀ j, SectionSpan Q e o B W (F j)) :
    ∃ a b c G H J, FrameEvent Q e o f d W (u,F) (a,G) ∧ FrameEvent Q e o f d W (a,G) (b,H) ∧
      FrameEvent Q e o f d W (b,H) (c,J) ∧ FrameEvent Q e o f d W (c,J) (u,F) ∧
      CarriedFrame Q e o f d a u ∧ CarriedFrame Q e o f d b a ∧ CarriedFrame Q e o f d c b ∧
      (∀ j, SectionSpan Q e o B W (G j) ∧ SectionSpan Q e o B W (H j) ∧ SectionSpan Q e o B W (J j)) ∧
      ¬ SameRow Q u a ∧ ¬ SameRow Q u b ∧ ¬ SameRow Q u c := by
  have back := (history_four (x:=u) (G:=F) (B:=B) (R:=R) w k' l' same dom s r valid).mpr
    ⟨am_refl,fun _ _ _ => Iff.rfl⟩
  obtain ⟨⟨a,G⟩,first,⟨b,H⟩,second,⟨c,J⟩,third,last⟩ := back
  obtain ⟨ua,sa,ra,ga⟩ := event_closed (B:=B) (R:=R) w k' l' same dom s r valid first
  obtain ⟨ab,sb,rb,gb⟩ := event_closed (B:=B) (R:=R) w k' l' same dom sa ra ga second
  obtain ⟨bc,sc,rc,gc⟩ := event_closed (B:=B) (R:=R) w k' l' same dom sb rb gb third
  obtain ⟨cu,_⟩ := event_closed (B:=B) (R:=R) w k' l' same dom sc rc gc last
  have live : ¬ SameRow Q u o := fun h => s.1.1 ((ah_anisotropic w s.1.2.1).mpr h)
  exact ⟨a,b,c,G,H,J,first,second,third,last,sa,sb,sc,fun j => ⟨ga j,gb j,gc j⟩,
    (frame_four w k' l' s r ua ab bc cu).2 live⟩

/-- Statements for an arbitrary fixed family of sections. -/
def EventLaws (Q : X → X → Prop) (e o f d u : X) (B : X → Prop)
    (W : X → X → X → Prop) (R : X → X → Prop) :=
  ∀ (ι : Type) (F : ι → X → X → Prop), (∀ j, SectionSpan Q e o B W (F j)) →
    (∀ T A, JointPower R (FrameEvent Q e o f d W (ι:=ι)) T A →
      ∃ x, T u x ∧ ap_value Q e o x x e ∧
        (∀ j, SectionSpan Q e o B W (SectionPull T (F j))) ∧
        A (u,F) (x,fun j => SectionPull T (F j)) ∧
        ∀ y G, A (u,F) (y,G) ↔ SameRow Q y x ∧ ∀ j, Equivalent (G j) (SectionPull T (F j))) ∧
    (∀ x G, FourEvents (FrameEvent Q e o f d W) (u,F) (x,G) ↔
      SameRow Q u x ∧ ∀ j, Equivalent (F j) (G j)) ∧
    ∃ a b c G H J, FrameEvent Q e o f d W (u,F) (a,G) ∧ FrameEvent Q e o f d W (a,G) (b,H) ∧
      FrameEvent Q e o f d W (b,H) (c,J) ∧ FrameEvent Q e o f d W (c,J) (u,F) ∧
      CarriedFrame Q e o f d a u ∧ CarriedFrame Q e o f d b a ∧ CarriedFrame Q e o f d c b ∧
      (∀ j, SectionSpan Q e o B W (G j) ∧ SectionSpan Q e o B W (H j) ∧ SectionSpan Q e o B W (J j)) ∧
      ¬ SameRow Q u a ∧ ¬ SameRow Q u b ∧ ¬ SameRow Q u c

theorem event_laws (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : ∀ S, TableAction K S ↔ TableAction W S) (dom : KeepsDomain B R)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R) : EventLaws Q e o f d u B W R := by
  intro ι F valid
  exact ⟨fun _ _ path => history_pull (B:=B) (R:=R) w k' l' same dom path s r valid,
    fun _ _ => history_four (B:=B) (R:=R) w k' l' same dom s r valid,event_cycle (B:=B) (R:=R) w k' l' same dom s r valid⟩

#print axioms event_closed
#print axioms event_cycle
#print axioms EventLaws
#print axioms event_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHSectionValue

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

/-- One event. The companion and the operator must be reconstructed
    from the current anchor and the carried determinant at every step. -/
def FrameEvent (Q : X → X → Prop) (e o f d : X) (K : X → X → X → Prop) {ι : Type}
    (a b : X × (ι → X → X → Prop)) :=
  ∃ v R, CarriedFrame Q e o f d a.1 v ∧ FrameTurn Q o K a.1 v R ∧
    R a.1 b.1 ∧ ∀ j, SectionMove R (a.2 j) (b.2 j)

theorem event_same (same : ∀ S, TableAction K S ↔ TableAction L S) (a b : X × (ι → X → X → Prop)) :
    FrameEvent Q e o f d K a b ↔ FrameEvent Q e o f d L a b := by
  constructor
  · rintro ⟨v,R,s,⟨r,h,g⟩,x,m⟩
    exact ⟨v,R,s,⟨(same R).mp r,h,g⟩,x,m⟩
  rintro ⟨v,R,s,⟨r,h,g⟩,x,m⟩
  exact ⟨v,R,s,⟨(same R).mpr r,h,g⟩,x,m⟩

theorem event_faces (sol : rax_solution Q e K L) (a b : X × (ι → X → X → Prop)) :
    FrameEvent Q e o f d K a b ↔ FrameEvent Q e o f d L a b :=
  event_same (fun S => (hs_same_group sol S).2) a b

theorem event_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R) :
    FrameEvent Q e o f d K (u,F) (x,G) ↔ R u x ∧ ∀ j, SectionMove R (F j) (G j) := by
  refine ⟨?_,fun h => ⟨v,R,s,r,h⟩⟩
  rintro ⟨y,S,t,⟨a,b,z,uz,yz⟩,ux,m⟩
  have yv := companion_unique w t s am_refl
  have vu := a.respects ((hs_point_rows w k' l' y v).2.mp yv) am_refl b
  have g : FrameTurn Q o K u v S := ⟨a,vu,z,uz,(ag_rows w yv am_refl am_refl).mp yz⟩
  have eq := turn_unique w k' l' s r g
  exact ⟨(eq u x).mpr ux,fun j _ _ h => m j ((eq _ _).mp h)⟩

/-- Generate exactly matching positive powers of two relations.
    The two relations may act on different carriers. -/
def JointPower {α β : Type} (R : α → α → Prop) (E : β → β → Prop)
    (T : α → α → Prop) (A : β → β → Prop) :=
  ∀ S : (α → α → Prop) → (β → β → Prop) → Prop, S R E →
    (∀ U V, S U V → S (Chain R U) (Chain E V)) → S T A

theorem power_action {α : Type} {E H : α → α → Prop} (act : TableAction W R)
    (dom : KeepsDomain B R) (path : JointPower R E T H) :
    TableAction W T ∧ KeepsDomain B T := by
  refine path (fun U _ => TableAction W U ∧ KeepsDomain B U) ⟨act,dom⟩ ?_
  rintro U V ⟨a,b⟩
  exact ⟨action_chain act a,by rintro _ _ ⟨_,xy,yz⟩; exact (dom xy).trans (b yz)⟩

/-- The event power has exactly the section transport of the corresponding
    power of the initial operator, even when all intermediate names vary. -/
theorem history_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (act : TableAction W R) (dom : KeepsDomain B R)
    (same : ∀ S, TableAction K S ↔ TableAction W S)
    (path : JointPower R (FrameEvent Q e o f d W) T A)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (valid : ∀ j, SectionSpan Q e o B W (F j)) :
    A (u,F) (x,G) ↔ T u x ∧ ∀ j, SectionMove T (F j) (G j) := by
  refine path (fun U V => ∀ i j F, CarriedFrame Q e o f d i j → FrameTurn Q o K i j R →
    (∀ a, SectionSpan Q e o B W (F a)) →
      (V (i,F) (x,G) ↔ U i x ∧ ∀ a, SectionMove U (F a) (G a))) ?_ ?_ u v F s r valid
  · intro i j H hv hr _
    exact (event_same same _ _).symm.trans (event_iff w k' l' hv hr)
  intro U V ih i j H hv hr good
  constructor
  · rintro ⟨⟨p,N⟩,step,tail⟩
    obtain ⟨ip,m⟩ := (event_iff w k' l' hv hr).mp ((event_same same _ _).mpr step)
    obtain ⟨new,op,_⟩ := turn_regenerate w k' l' hv hr ip
    have ok (a : ι) : SectionSpan Q e o B W (N a) := by
      obtain ⟨span,_,uniq⟩ := section_pull act dom (good a)
      exact fun _ col mul add eq => eq _ _ (span _ col mul add eq)
        (fun l z => ((uniq _).mp (m a) l z).symm)
    obtain ⟨px,n⟩ := (ih p i N new op ok).mp tail
    refine ⟨⟨p,ip,px⟩,?_⟩
    rintro a _ _ ⟨_,lp,pq⟩ z
    exact (m a lp z).trans (n a pq z)
  rintro ⟨⟨p,ip,px⟩,m⟩
  let N := fun a => SectionPull R (H a)
  have move (a : ι) : SectionMove R (H a) (N a) := (section_pull act dom (good a)).2.1
  obtain ⟨new,op,_⟩ := turn_regenerate w k' l' hv hr ip
  refine ⟨(p,N),(event_same same _ _).mp ((event_iff w k' l' hv hr).mpr ⟨ip,move⟩),
    (ih p i N new op (fun a => (section_pull act dom (good a)).1)).mpr ⟨px,?_⟩⟩
  intro a l q lq z
  obtain ⟨b,bl⟩ := act.onto l
  exact (move a bl z).symm.trans (m a ⟨l,bl,lq⟩ z)

#print axioms FrameEvent
#print axioms event_faces
#print axioms event_iff
#print axioms JointPower
#print axioms power_action
#print axioms history_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

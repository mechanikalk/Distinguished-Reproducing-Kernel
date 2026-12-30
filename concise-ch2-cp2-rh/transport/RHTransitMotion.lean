import RHTransitCriterion


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The directional statement extends to arbitrary inputs and every
    reference, including a blank one. -/
theorem transit_agreement (sym : ∀ x y, Q x y → Q y x)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (xu : LocalStep Q e f x u) (yv : LocalStep Q e f y v) :
    Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
  have one := lift_step sym eq
  constructor
  · intro xy
    obtain ⟨w,xw,all⟩ := (eq k x y).mp xy
    exact fun i ki => (local_deterministic sym one xu xw i).trans (all v yv i ki)
  intro uv
  exact (eq k x y).mpr ⟨u,xu,fun _ yw i ki =>
    (uv i ki).trans (local_deterministic sym one yv yw i)⟩

/-- The two outputs, full directional agreement, and the meaning
    of the unit graph all hold at one and the same pair of marks. -/
theorem transit_motion (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have input := transit_inputs h
  obtain ⟨sym,ee,reach,point,f,ff,see,each,forward⟩ := normalize_inputs input
  obtain ⟨rot,fe,inv,eq,o,zero,_⟩ := shared_motion
    ⟨sym,ee,reach,point,ff,see,each,forward⟩
  have step := lift_step sym eq
  have whole := (self_return_iff.mp (table_cells h.1)).2.2
  obtain ⟨d,fd,de⟩ := (local_step_data sym ee whole rot fe step).2
  obtain ⟨_,_,_,s⟩ := normalize_criterion.mpr input
  have read := contact_translate (contact_directions s ee) rot fe step fd de
  have unit := (transit_add h).2 o e zero (.inl am_refl)
  refine ⟨o,f,zero,ff,each,fun _ _ _ _ _ => transit_agreement sym eq,?_,unit.1,rot,fe,inv⟩
  intro x y
  refine Iff.trans ?_ ((read x y).trans (unit.1 x y).symm)
  exact ⟨fun xy => ⟨y,xy,am_refl⟩,fun ⟨_,xu,uy⟩ => step_output xu uy⟩

#print axioms transit_agreement
#print axioms transit_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

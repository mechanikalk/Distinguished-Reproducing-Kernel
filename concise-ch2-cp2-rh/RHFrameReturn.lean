import RHSharedFrame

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

/-- Both adjoints and both section histories for one frame return. -/
def ReturnLaws (Q : X → X → Prop) (e o f d u v : X) (K L : X → X → X → Prop)
    (R : X → X → Prop) :=
  FrameTurn Q o K u v R ∧ FrameTurn Q o L u v R ∧
  (∀ S, FrameTurn Q o K u v S → Equivalent S R) ∧
  (∀ x, R u x → CarriedFrame Q e o f d x u ∧ FrameTurn Q o K x u R ∧
    ∀ S, FrameTurn Q o K x u S → Equivalent S R) ∧
  (∀ x y, Chain R R x y ↔ IntrinsicSum Q x y o) ∧
  (∀ x y p q a b, R x p → R y q → ap_value Q e o p y a → ap_value Q e o x q b →
    IntrinsicSum Q a b o) ∧
  (∀ i, Turn Q e o i → ∃ H, (∀ x y, H x y ↔ ∃ p, R x p ∧ am_mul Q e o i p y) ∧
    TableAction K H ∧ TableAction L H ∧ (∀ x y, Chain H H x y ↔ SameRow Q x y) ∧
    (∀ x y p q a, H x p → H y q → (ap_value Q e o p y a ↔ ap_value Q e o x q a))) ∧
  EventLaws Q e o f d u (fun _ => True) K R ∧ EventLaws Q e o f d u (rball Q e o) L R ∧
  ∃ h a x y, IntrinsicSum Q h h e ∧ ro_positive Q e o h ∧
    am_mul Q e o a u x ∧ R x y ∧ rball Q e o x ∧ rball Q e o y ∧
    ap_value Q e o x x h ∧ ap_value Q e o x y o ∧
    ¬ Equivalent (fun t z => K t x z) (fun t z => K t y z) ∧
    ¬ Equivalent (fun t z => rball Q e o t ∧ L t x z) (fun t z => rball Q e o t ∧ L t y z)

theorem frame_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) : ∃ R, ReturnLaws Q e o f d u v K L R := by
  obtain ⟨R,r,t⟩ := turn_build w k' l' s
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  exact ⟨R,r,t,fun _ a => turn_unique w k' l' s a r,fun _ => turn_regenerate w k' l' s r,
    frame_square w k' l' s r,fun _ _ _ _ _ _ => frame_skew w k' l' s r,
    fun _ => frame_hamiltonian w k' l' s r,
    event_laws (B:=fun _ => True) (R:=R) w k' l' (fun _ => Iff.rfl) (fun _ => Iff.rfl) s r,
    event_laws (B:=rball Q e o) (R:=R) w k' l' (fun _ => (hs_same_group sol _).2)
      (action_ball w k' l' r.1) s r,frame_marker w pin k' l' s r⟩

def FrameLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  SharedFrame Q e o K L ∧ ValueLaws Q e o (fun _ => True) K ∧ ValueLaws Q e o (rball Q e o) L ∧
  (∃ i, Turn Q e o i) ∧ (∃ v R, CarriedFrame Q e o f e e v ∧ ReturnLaws Q e o f e e v K L R) ∧
  ∀ u d, ap_value Q e o u u e → NormAt Q e o d e →
    ∃ v R, CarriedFrame Q e o f d u v ∧
      (∀ y, ap_value Q e o u y o → wa Q e f o u y d → SameRow Q y v) ∧
      ReturnLaws Q e o f d u v K L R

theorem frame_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : FrameLaws Q e o f K L := by
  obtain ⟨kc,lc⟩ := value_laws w pin k' l'
  obtain ⟨v,s,_⟩ := companion w (ap_scalar w am_unit) (d:=e) ⟨e,am_star_one,am_one_left⟩
  obtain ⟨R,h⟩ := frame_return w pin k' l' s
  refine ⟨shared_frame w pin k' l',kc,lc,turn_exists w,⟨v,R,s,h⟩,?_⟩
  intro u d uu phase
  obtain ⟨y,t,unique⟩ := companion w uu phase
  obtain ⟨S,a⟩ := frame_return w pin k' l' t
  exact ⟨y,S,t,unique,a⟩

theorem frames_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ FrameLaws Q e o f K L ∧
      hs_member K L (FrameLaws Q e o f K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := frame_laws w pin k' l'
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem frame_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ FrameLaws Q e o f K L ∧
      hs_member K L (FrameLaws Q e o f K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,frames_from_datum h⟩

#print axioms ReturnLaws
#print axioms frame_return
#print axioms FrameLaws
#print axioms frame_laws
#print axioms frames_from_datum
#print axioms frame_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

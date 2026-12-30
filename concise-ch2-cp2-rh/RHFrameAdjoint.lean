import RHFrameTurn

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
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

theorem frame_four (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (xa : R x a) (ab : R a b) (bc : R b c) (cy : R c y) :
    SameRow Q x y ∧ (¬ SameRow Q x o → ¬ SameRow Q x a ∧ ¬ SameRow Q x b ∧ ¬ SameRow Q x c) := by
  have sq := frame_square w k' l' s r
  have xb := (sq x b).mp ⟨a,xa,ab⟩
  have by' := (sq b y).mp ⟨c,bc,cy⟩
  have xy := an_unique w (an_swap w xb) by'
  refine ⟨xy,?_⟩
  intro live
  have ne : ¬ SameRow Q x b := fun h => live ((an_fixed w xb).mp h)
  have lift := fun i j => (hs_point_rows w k' l' i j).2.mp
  refine ⟨fun h => ne ?_,ne,fun h => ne ?_⟩
  · exact am_trans h ((hs_action_linear w k' l' r.1).2.1
      (r.1.respects (lift _ _ h) am_refl xa) ab)
  have xx : R x x := r.1.respects (lift _ _ (am_rev h)) (lift _ _ (am_rev xy)) cy
  have ax := (hs_action_linear w k' l' r.1).2.1 xa xx
  exact (hs_action_linear w k' l' r.1).2.1 xx (r.1.respects (lift _ _ ax) am_refl ab)

/-- R† = −R, expressed at two independent evaluations. -/
theorem frame_skew (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (xp : R x p) (yq : R y q) (py : ap_value Q e o p y a) (xq : ap_value Q e o x q b) :
    IntrinsicSum Q a b o := by
  obtain ⟨t,qt⟩ := r.1.total q
  have yt := (frame_square w k' l' s r y t).mp ⟨q,yq,qt⟩
  have pt := (hs_action_linear w k' l' r.1).1 xp qt xq
  obtain ⟨z,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have zo := ap_unique w (ah_add_right w py pt yt ab) (ap_null w (ra_origin w) p)
  exact (ag_rows w am_refl am_refl zo).mp ab

/-- Compose the frame turn with either recovered central quarter-turn.
    The result is an involution and its own adjoint. -/
theorem frame_hamiltonian (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R)
    (hi : Turn Q e o i) :
    ∃ H, (∀ x y, H x y ↔ ∃ p, R x p ∧ am_mul Q e o i p y) ∧
      TableAction K H ∧ TableAction L H ∧
      (∀ x y, Chain H H x y ↔ SameRow Q x y) ∧
      (∀ x y p q a, H x p → H y q → (ap_value Q e o p y a ↔ ap_value Q e o x q a)) := by
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w hi)
  have g := hs_phase_central w k' l' ij (turn_star w hi ij).2 (R:=am_mul Q e o i)
    (fun _ _ => Iff.rfl)
  let H := Chain R (am_mul Q e o i)
  have act : TableAction K H := action_chain r.1 g.1
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have sq {x y z : X} (xy : H x y) (yz : H y z) : SameRow Q x z := by
    obtain ⟨p,xp,py⟩ := xy
    obtain ⟨q,yq,qz⟩ := yz
    obtain ⟨t,pt⟩ := r.1.total p
    have tq := (hs_action_linear w k' l' r.1).2.2.2 pt yq py
    obtain ⟨n,en,ii⟩ := hi
    have xt := (frame_square w k' l' s r x t).mp ⟨p,xp,pt⟩
    exact an_unique w (an_swap w xt) (an_twice w en ii tq qz)
  have inv {x y : X} (xy : H x y) : H y x := by
    obtain ⟨z,yz⟩ := act.total y
    exact act.respects am_refl ((hs_point_rows w k' l' z x).2.mp (am_rev (sq xy yz))) yz
  refine ⟨H,fun _ _ => Iff.rfl,act,(hs_same_group sol H).2.mp act,?_,?_⟩
  · intro x y
    refine ⟨by rintro ⟨_,xp,py⟩; exact sq xp py,?_⟩
    intro xy
    obtain ⟨p,xp⟩ := act.total x
    exact ⟨p,xp,act.respects am_refl ((hs_point_rows w k' l' x y).2.mp xy) (inv xp)⟩
  intro x y p q a xp yq
  obtain ⟨keep,_⟩ := hs_action_linear w k' l' act
  exact ⟨keep (inv xp) yq,keep xp (inv yq)⟩

#print axioms frame_four
#print axioms frame_skew
#print axioms frame_hamiltonian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

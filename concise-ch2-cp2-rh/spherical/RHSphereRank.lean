import RHSphereAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- The same two unit directions span every row. Any further
    direction perpendicular to both has the zero row. -/
theorem sphere_rank (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o e u v) :
    (∀ x, ∃ a b, ap_value Q e o x u a ∧ ap_value Q e o x v b ∧ FrameSum Q e o u v a b x) ∧
    (∀ x, ap_value Q e o x u o → ap_value Q e o x v o → SameRow Q x o) := by
  constructor
  · intro x
    obtain ⟨a,b,sum⟩ := frame_expansion w basis x
    obtain ⟨_,_,au,bv,_⟩ := id sum
    obtain ⟨xu,xv⟩ := frame_sum_read w basis sum
      (am_one_right w (ad_axis w au)) (am_one_right w (ad_axis w bv))
    exact ⟨a,b,xu,xv,sum⟩
  exact fun x xu xv => frame_separates w basis xu (ap_zero w u) xv (ap_zero w v)

/-- One selected transformation supplies the pair formula, trace,
    both adjoint identities and preservation of the two tables. -/
def PairReturn (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) : Prop :=
  PlaneFrame Q e o e e f ∧
  (∀ u v, PlaneFrame Q e o e u v →
    (∀ x, ∃ a b, ap_value Q e o x u a ∧ ap_value Q e o x v b ∧ FrameSum Q e o u v a b x) ∧
    (∀ x, ap_value Q e o x u o → ap_value Q e o x v o → SameRow Q x o)) ∧
  (∃ i, Turn Q e o i) ∧
  ∃ R, FrameTurn Q o K e f R ∧ FrameTurn Q o L e f R ∧
    (∀ S, FrameTurn Q o K e f S → Equivalent S R) ∧
    (∀ x y, R x y ↔ ∃ a b c, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      IntrinsicSum Q a c o ∧ FrameSum Q e o e f b c y) ∧
    (∀ t, PlaneTrace Q e o f R t ↔ SameRow Q t o) ∧
    (∀ x y, Chain R R x y ↔ IntrinsicSum Q x y o) ∧
    (∀ x y p q a b, R x p → R y q → ap_value Q e o p y a → ap_value Q e o x q b →
      IntrinsicSum Q a b o) ∧
    (∀ i, Turn Q e o i → ∃ H, (∀ x y, H x y ↔ ∃ p, R x p ∧ am_mul Q e o i p y) ∧
      TableAction K H ∧ TableAction L H ∧ (∀ x y, Chain H H x y ↔ SameRow Q x y) ∧
      (∀ x y p q a, H x p → H y q → (ap_value Q e o p y a ↔ ap_value Q e o x q a)))

theorem sphere_action (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : PairReturn Q e o f K L := by
  have eo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have basis : CarriedFrame Q e o f e e f :=
    ⟨⟨am_one_live w,ap_scalar w am_unit,trace_basis w,
      (ap_coordinates w eo am_zero_left am_unit).2⟩,wa_unit w⟩
  obtain ⟨R,act,partner⟩ := turn_build w kval lval basis
  exact ⟨basis.1,fun _ _ => sphere_rank w,turn_exists w,R,act,partner,
    fun _ other => turn_unique w kval lval basis other act,
    sphere_pair w kval lval basis act,sphere_trace w kval lval basis act,
    frame_square w kval lval basis act,fun _ _ _ _ _ _ => frame_skew w kval lval basis act,
    fun _ => frame_hamiltonian w kval lval basis act⟩

#print axioms sphere_rank
#print axioms PairReturn
#print axioms sphere_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

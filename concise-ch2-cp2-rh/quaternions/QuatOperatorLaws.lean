import QuatStar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

theorem quat_act_scale (w : rw_marked Q e o f M D P)
    (h : QuatAct Q e o f a b x y) (sk : am_star Q e o k k)
    (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v) :
    QuatAct Q e o f a b u v := by
  obtain ⟨t,p,q,xt,ax,bt,pq⟩ := h
  have rk := ad_axis w kx
  obtain ⟨s,kt,_⟩ := am_total w rk t
  obtain ⟨r,kp,_⟩ := am_total w rk p
  obtain ⟨l,kq,_⟩ := am_total w rk q
  have swap {c x y u v : X} (cx : am_mul Q e o c x y)
      (xu : am_mul Q e o k x u) (yv : am_mul Q e o k y v) : am_mul Q e o c u v := by
    obtain ⟨d,kc,_⟩ := am_total w rk c
    obtain ⟨z,cu,_⟩ := am_total w (ad_axis w cx) u
    exact am_move w cu am_refl am_refl
      (am_rev (am_assoc w (aq_comm w kc (ad_axis w cx)) xu (am_compose w kc cx yv) cu))
  exact ⟨s,r,l,quat_j_scale w xt sk kx kt,swap ax kx kp,swap bt kt kq,ag_distrib w pq kp kq ky⟩

def QuatOperatorLaws (Q : X → X → Prop) (e o f : X) : Prop :=
  (∀ x, ∃ u, QuatJ Q e o f x u) ∧ QuatJ Q e o f f e ∧
  (∀ x u v, QuatJ Q e o f x u → QuatJ Q e o f u v → IntrinsicSum Q x v o) ∧
  (∀ x u a b y v, QuatJ Q e o f x u → am_star Q e o a b →
    am_mul Q e o a x y → am_mul Q e o b u v → QuatJ Q e o f y v) ∧
  (∀ a x y, am_mul Q e o a x y → QuatAct Q e o f a o x y) ∧
  (∀ x y, QuatJ Q e o f x y → QuatAct Q e o f o e x y) ∧
  (∀ a b, Aligned Q e a → Aligned Q e b →
    (∀ x, ∃ y, QuatAct Q e o f a b x y) ∧ QuatDiagonal Q e o a (QuatAct Q e o f a b)) ∧
  (∀ a b c d x y u v, QuatAct Q e o f a b x y → QuatAct Q e o f c d u v →
    SameRow Q a c → SameRow Q b d → SameRow Q x u → SameRow Q y v) ∧
  (∀ y, ∃ a b, Aligned Q e a ∧ Aligned Q e b ∧ QuatAct Q e o f a b f y) ∧
  (∀ a b c d x y, QuatAct Q e o f a b f x → QuatAct Q e o f c d f y →
    SameRow Q x y → SameRow Q a c ∧ SameRow Q b d) ∧
  (∀ a L, QuatDiagonal Q e o a L ↔ Aligned Q e a ∧
    ∃ b, Aligned Q e b ∧ ∀ x y, L x y ↔ QuatAct Q e o f a b x y) ∧
  (∀ a b x y k u v, QuatAct Q e o f a b x y → am_star Q e o k k →
    am_mul Q e o k x u → am_mul Q e o k y v → QuatAct Q e o f a b u v) ∧
  (∀ a b c d x p q u v r, QuatAct Q e o f a b x p → QuatAct Q e o f c d x q →
    QuatSum Q a b c d u v → IntrinsicSum Q p q r → QuatAct Q e o f u v x r) ∧
  (∀ a b c d u v x y z, QuatMul Q e o a b c d u v →
    QuatAct Q e o f c d x y → QuatAct Q e o f a b y z → QuatAct Q e o f u v x z) ∧
  (∀ a b c d u v x y, QuatAct Q e o f c d f x → QuatAct Q e o f a b x y →
    QuatAct Q e o f u v f y → QuatMul Q e o a b c d u v) ∧
  (∀ a b n x y r s, QuatNorm Q e o a b n → QuatAct Q e o f a b x y →
    ap_value Q e o x x r → am_mul Q e o n r s → ap_value Q e o y y s)

theorem quat_operator_laws (w : rw_marked Q e o f M D P) : QuatOperatorLaws Q e o f :=
  ⟨quat_j_total w,quat_j_mark w,fun _ _ _ => quat_j_twice w,
    fun _ _ _ _ _ _ => quat_j_scale w,fun _ _ _ => quat_scalar w,fun _ _ => quat_perp w,
    fun _ _ ra rb => ⟨quat_act_total w ra rb,quat_diagonal w ra rb⟩,
    fun _ _ _ _ _ _ _ _ => quat_act_congr w,quat_realize w,fun _ _ _ _ _ _ => quat_faithful w,
    fun _ _ => quat_diagonal_iff w,fun _ _ _ _ _ _ _ => quat_act_scale w,
    fun _ _ _ _ _ _ _ _ _ _ h j s => quat_add w h j s.1 s.2,
    fun _ _ _ _ _ _ _ _ _ => quat_compose w,fun _ _ _ _ _ _ _ _ => quat_product_forced w,
    fun _ _ _ _ _ _ _ => quat_act_norm w⟩

#print axioms quat_act_scale
#print axioms QuatOperatorLaws
#print axioms quat_operator_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

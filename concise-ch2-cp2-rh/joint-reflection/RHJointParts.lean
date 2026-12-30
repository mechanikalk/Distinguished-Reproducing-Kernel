import RHWindowReturn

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

/-- The two parts use the same scalar and its recovered adjoint.
    H = d + d*, J = d - d*. Their product is z - z* for z = d². -/
theorem joint_parts (w : rw_marked Q e o f M D P)
    (db : am_star Q e o d b) (dm : am_mul Q e o d b m)
    (dz : am_mul Q e o d d z) (dh : IntrinsicSum Q d b H) (bj : IntrinsicSum Q b J d)
    (hr : NormAt Q e o H R) (jw : NormAt Q e o J W)
    (mm : IntrinsicSum Q m m u) (uu : IntrinsicSum Q u u v) :
    am_star Q e o H H ∧ (∃ j, am_star Q e o J j ∧ IntrinsicSum Q J j o) ∧
    IntrinsicSum Q R W v ∧
    ∃ y p q, am_star Q e o z y ∧ IntrinsicSum Q y p z ∧
      am_mul Q e o J H p ∧ NormAt Q e o p q ∧ am_mul Q e o W R q := by
  have group := an_group w
  have bd := am_star_rev w db
  have rb := am_star_axis w bd
  have sh := ap_star_add w db bd dh (an_swap w dh)
  have rj := az_diff_axis w rb (am_star_axis w db) bj
  obtain ⟨j,jj,_⟩ := group.inverse J
  obtain ⟨k,_,jk,_⟩ := am_star_total w rj
  obtain ⟨_,dk⟩ := group.reversible.toProbeSum.total d k
  have dk' := (ag_rows w am_refl am_refl
    (am_star_congr w (ap_star_add w bd jk bj dk) db am_refl)).mp dk
  have kj := group.cancel dk' (ro_back w bj jj) am_refl
  have energy := interval_parallelogram w ⟨b,db,dm⟩ ⟨d,bd,aq_comm w dm rb⟩ dh bj hr jw mm uu
  refine ⟨sh,⟨j,am_star_move w jk am_refl kj,jj⟩,energy,?_⟩
  obtain ⟨y,bb,_⟩ := am_total w rb b
  obtain ⟨p,yp⟩ := group.reversible.onto y z
  have jh := powers_difference w dz bb bj dh yp
  obtain ⟨r,_,pr,_⟩ := am_star_total w (am_closed w jh (am_star_axis w sh))
  obtain ⟨q,pq,_⟩ := am_total w (am_star_axis w pr) r
  have np : NormAt Q e o p q := ⟨r,pr,pq⟩
  exact ⟨y,p,q,ac_star_product w db db dz bb,yp,jh,np,norm_mul w jw hr jh np⟩

/-- Multiplication by H is self-adjoint on the whole plane.
    Multiplication by J has adjoint multiplication by -J. -/
theorem joint_operators (w : rw_marked Q e o f M D P)
    (sh : am_star Q e o H H) (sj : ∃ j, am_star Q e o J j ∧ IntrinsicSum Q J j o) :
    (∀ x y u v a, am_mul Q e o H x y → am_mul Q e o H u v →
      (ap_value Q e o y u a ↔ ap_value Q e o x v a)) ∧
    (∀ x y u v t a, am_mul Q e o J x y → am_mul Q e o J u v → IntrinsicSum Q v t o →
      (ap_value Q e o y u a ↔ ap_value Q e o x t a)) := by
  refine ⟨fun _ _ _ _ _ hx hu => adjoint_pairing w sh hx hu,?_⟩
  intro x y u v t a jx ju vt
  obtain ⟨j,jj,neg⟩ := sj
  obtain ⟨_,mul,_⟩ := am_total w (am_star_axis w (am_star_rev w jj)) u
  have same := an_unique w (ad_right w (an_group w) neg ju mul am_zero_left) vt
  exact adjoint_pairing w jj jx (am_move w mul am_refl am_refl same)

#print axioms joint_parts
#print axioms joint_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

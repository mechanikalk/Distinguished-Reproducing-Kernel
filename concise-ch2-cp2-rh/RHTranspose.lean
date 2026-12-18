import RHProbe
import RHScalarNorm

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

/-- Compare a pair with its transpose on both tables. Repeat at the
    doubled first argument to resolve any ambiguity in the cubic. -/
def SymmetricRead (Q : X → X → Prop) (K L : X → X → X → Prop) (x y : X) : Prop :=
  hs_match K L x y y x ∧ ∃ u v, IntrinsicSum Q x x u ∧ IntrinsicSum Q y y v ∧
    hs_match K L u y v x

/-- A single common pairing gives common output names on both faces. -/
theorem pair_outputs (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v a) :
    hs_match K L x y u v := by
  obtain ⟨⟨k,⟨_,p,d⟩,_⟩,⟨l,⟨_,r,s,q,h⟩,_⟩⟩ := ac_total w x y
  exact ⟨⟨k,(k' _ _ _).mpr ⟨_,p,d⟩,(k' _ _ _).mpr
    ⟨_,ap_compat w uv am_refl am_refl (ap_unique w xy p),d⟩⟩,
    l,(l' _ _ _).mpr ⟨_,r,s,q,h⟩,(l' _ _ _).mpr
    ⟨_,r,s,ap_compat w uv am_refl am_refl (ap_unique w xy q),h⟩⟩

/-- Exact label comparisons test whether a pairing is self-adjoint. -/
theorem transpose_real (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) :
    SymmetricRead Q K L x y ↔ am_star Q e o a a := by
  constructor
  · rintro ⟨first,u,v,xx,yy,second⟩
    obtain ⟨b,_,ab,_⟩ := am_star_total w xy.1
    have yx := hs_match_twice w xy xx yy (hs_match_tables k' l' first)
      (hs_match_tables k' l' second)
    exact am_star_move w ab am_refl (ap_unique w (ap_swap w xy ab) yx)
  intro aa
  have yx := ap_swap w xy aa
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,xx⟩ := total x x
  obtain ⟨v,yy⟩ := total y y
  obtain ⟨b,ab⟩ := total a a
  exact ⟨pair_outputs w k' l' xy yx,u,v,xx,yy,pair_outputs w k' l'
    (ap_add w xy xy xx ab) (ap_add w yx yx yy ab)⟩

/-- The reference scalar c need not be real. Its nonzero norm
    cancels from the two readings of x = c a against c. -/
theorem transpose_ratio (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (live : ¬ SameRow Q c o) (ra : Aligned Q e a) (ca : am_mul Q e o c a x) :
    SymmetricRead Q K L x c ↔ am_star Q e o a a := by
  obtain ⟨n,cn⟩ := scalar_norm w (ad_axis w ca)
  have cc := norm_pair_axis w cn
  have nz : ¬ SameRow Q n o := fun h => live ((norm_zero w cn).mp h)
  obtain ⟨b,rb,ab,_⟩ := am_star_total w ra
  obtain ⟨u,an',_⟩ := am_total w ra n
  obtain ⟨v,bn,_⟩ := am_total w rb n
  have xc := ap_linear w cc (aq_comm w ca ra) an'
  have star := ac_star_product w ab (ro_self w (ro_diag w cc)) an' bn
  apply (transpose_real w k' l' xc).trans
  constructor
  · intro uu
    have vu := am_star_congr w star uu am_refl
    exact am_star_move w ab am_refl ((am_cancel w nz
      (aq_comm w bn cc.1) (aq_comm w an' cc.1)).mpr vu)
  exact fun aa => ac_star_product w aa (ro_self w (ro_diag w cc)) an' an'

#print axioms pair_outputs
#print axioms transpose_real
#print axioms transpose_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

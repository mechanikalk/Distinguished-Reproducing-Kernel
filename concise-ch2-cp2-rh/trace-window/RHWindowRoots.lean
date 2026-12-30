import RHPowersReturn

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

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- The comparison x ≤ y uses the recovered cone of real squares. -/
def WindowLe (Q : X → X → Prop) (e o x y : X) : Prop :=
  ∃ d, ro_real_square Q e o d ∧ IntrinsicSum Q x d y

/-- When sum and product are real the adjoint operation either
    fixes the two roots separately or exchanges them. -/
theorem window_split (w : rw_marked Q e o f M D P)
    (st : am_star Q e o t t) (sn : am_star Q e o n n)
    (sum : IntrinsicSum Q α β t) (prod : am_mul Q e o α β n) :
    (am_star Q e o α α ∧ am_star Q e o β β) ∨ am_star Q e o α β := by
  have group := an_group w
  obtain ⟨u,ru,au,_⟩ := am_star_total w (ad_axis w prod)
  obtain ⟨v,_,bv,_⟩ := am_star_total w (az_diff_axis w (ad_axis w prod) (am_star_axis w st) sum)
  obtain ⟨_,uv⟩ := group.reversible.toProbeSum.total u v
  obtain ⟨_,mul,_⟩ := am_total w ru v
  have back := am_star_congr w (ap_star_add w au bv sum uv) st am_refl
  have back' := am_star_congr w (ac_star_product w au bv prod mul) sn am_refl
  have uv' := (ag_rows w am_refl am_refl back).mp uv
  rcases repeat_split w uv' sum (am_move w mul am_refl am_refl back') prod with same|same
  · have same' := group.cancel ((ag_rows w same am_refl am_refl).mp uv') sum am_refl
    exact .inl ⟨am_star_move w au am_refl same,am_star_move w bv am_refl same'⟩
  exact .inr (am_star_move w au am_refl same)

/-- Apply the upper estimate also to the negatives of the two roots.
    The second conclusion says that 2b+t is nonnegative. -/
theorem window_bounds (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (sum : IntrinsicSum Q α β t) (prod : am_mul Q e o α β n)
    (dbl : IntrinsicSum Q b b l) (ab : am_star Q e o α β) :
    WindowLe Q e o t l ∧ ∃ B, ro_real_square Q e o B ∧ IntrinsicSum Q l t B := by
  refine ⟨powers_real_bound w pb bb ab prod sum dbl,?_⟩
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨u,au,_⟩ := group.inverse α
  obtain ⟨v,bv,_⟩ := group.inverse β
  have uv := signed_product_cancel w (ad_axis w prod) (am_star_axis w (am_star_rev w ab)) prod
    (show hs_sign Q o false α u from au) (show hs_sign Q o false β v from bv)
  obtain ⟨y,_,uy,_⟩ := am_star_total w (ad_axis w uv)
  obtain ⟨_,by'⟩ := total β y
  have same := am_star_congr w (ap_star_add w ab uy au by') am_star_zero am_refl
  have star := am_star_move w uy am_refl (group.cancel by' bv same)
  obtain ⟨_,neg⟩ := total u v
  have inv := raq_medial w au bv sum neg (group.reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨B,pB,nb⟩ := powers_real_bound w pb bb star uv neg dbl
  exact ⟨B,pB,ro_back w (an_swap w nb) (an_swap w inv)⟩

#print axioms WindowLe
#print axioms window_split
#print axioms window_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

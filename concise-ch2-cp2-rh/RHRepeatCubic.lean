import RHWordCube
import RHCubeBound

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
variable {K L : X → X → X → Prop}

/-- The reciprocal of a cube is a cube, including the convention
    for a vanishing denominator. Preserve the given output name. -/
theorem repeat_inverse (w : rw_marked Q e o f M D P)
    (at' : hs_cube Q e o a t) (inv : ac_recip Q e o t x) :
    ∃ b, hs_cube Q e o b x := by
  rcases inv with ⟨_,xo⟩|tx
  · exact ⟨o,o,am_zero_left,am_move w am_zero_left am_refl am_refl (am_rev xo)⟩
  have nt : ¬ SameRow Q t o := fun h => am_one_live w ((am_zero w tx).mpr (.inl h))
  obtain ⟨b,rb,_,_,ab,_⟩ := am_inverse w (cube_input w at').1
    (fun h => nt ((hs_cube_zero w at').mpr h))
  obtain ⟨j,bj,_⟩ := denominator_cube w rb
  obtain ⟨u,tj,_⟩ := am_total w (ad_axis w tx) j
  have one := cube_same w (hs_cube_product w at' bj ab tj) ⟨e,am_one_left,am_one_left⟩
  have jx := (am_cancel w nt tj tx).mpr one
  obtain ⟨d,bb,bd⟩ := bj
  exact ⟨b,d,bb,am_move w bd am_refl am_refl jx⟩

theorem repeat_label (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : ∃ a b, K a b x ∨ L a b x) : ∃ a, hs_cube Q e o a x := by
  obtain ⟨a,b,h|h⟩ := hx
  · obtain ⟨d,_,dx⟩ := (hs_compact w).mp ((k' _ _ _).mp h)
    exact ⟨d,dx⟩
  obtain ⟨_,_,_,dt,tx⟩ := (hs_partner w).mp ((l' _ _ _).mp h)
  exact repeat_inverse w dt tx

/-- The pairing of two emitted values is itself a cube. The
    conjugation belongs on the second scalar. -/
theorem repeat_factor (w : rw_marked Q e o f M D P)
    (ax : hs_cube Q e o a x) (by' : hs_cube Q e o b y) :
    ∃ d r, hs_cube Q e o d r ∧ ap_value Q e o x y r := by
  obtain ⟨c,rc,bc,_⟩ := am_star_total w (cube_input w by').1
  obtain ⟨v,cv,_⟩ := denominator_cube w rc
  obtain ⟨d,ac,_⟩ := am_total w (cube_input w ax).1 c
  obtain ⟨r,xv,_⟩ := am_total w (cube_input w ax).2 v
  exact ⟨d,r,hs_cube_product w ax cv ac xv,
    hs_pair_product w (am_star_rev w (cube_adjoint w bc by' cv)) xv⟩

/-- Emit any cube and its adjoint by reading a single compact cell
    in both orders. No new root is needed for this step. -/
theorem repeat_emit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (cu : hs_cube Q e o c u) :
    ∃ p v, K p e u ∧ K e p v ∧ am_star Q e o u v := by
  have rc := (cube_input w cu).1
  obtain ⟨p,ep⟩ := (an_group w).reversible.onto e c
  have rp := az_diff_axis w am_unit rc ep
  obtain ⟨q,rq,pq,_⟩ := am_star_total w rp
  obtain ⟨b,eq⟩ := (an_group w).reversible.toProbeSum.total e q
  have cb := ap_star_add w am_star_one pq ep eq
  obtain ⟨v,bv,_⟩ := denominator_cube w (an_sum_axis w am_unit rq eq)
  have uv := cube_adjoint w cb cu bv
  have pe := ap_scalar w rp
  obtain ⟨i,ci,ciu⟩ := cu
  obtain ⟨j,bj,bjv⟩ := bv
  exact ⟨p,v,(k' _ _ _).mpr ⟨p,pe,c,i,ep,ci,ciu⟩,
    (k' _ _ _).mpr ⟨q,ap_swap w pe pq,b,j,eq,bj,bjv⟩,uv⟩

/-- For a cube d³ choose c with c²=d and put p=c−1. Reading p
    against the unit in both orders gives c³ and its adjoint.
    Their ordered pairing is (c³)²=d³. -/
theorem repeat_root (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (dr : hs_cube Q e o d r) :
    ∃ p u v, K p e u ∧ K e p v ∧ ap_value Q e o u v r := by
  obtain ⟨c,rc,cc⟩ := rr_root w (cube_input w dr).1
  obtain ⟨u,cu,ru⟩ := denominator_cube w rc
  obtain ⟨p,v,pe,ep,uv⟩ := repeat_emit w k' cu
  obtain ⟨t,uu,_⟩ := am_total w ru u
  have tr := cube_same w (hs_cube_product w cu cu cc uu) dr
  exact ⟨p,u,v,pe,ep,hs_pair_product w uv (am_move w uu am_refl am_refl tr)⟩

/-- Every ordered comparison of two outputs can be reproduced
    by reading one compact cell forward and backward. Both tables
    agree for every label, even if some rows have several names. -/
theorem repeat_cubic (s : rax_solution Q e K L) (x y : X)
    (hx : ∃ a b, K a b x ∨ L a b x) (hy : ∃ c d, K c d y ∨ L c d y) :
    ∃ p u v, K p e u ∧ K e p v ∧
      (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z) := by
  obtain ⟨o,f,M,D,P,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,ax⟩ := repeat_label w k' l' hx
  obtain ⟨_,by'⟩ := repeat_label w k' l' hy
  obtain ⟨_,_,dr,xy⟩ := repeat_factor w ax by'
  obtain ⟨p,u,v,pe,ep,uv⟩ := repeat_root w k' dr
  have same (a : X) : ap_value Q e o x y a ↔ ap_value Q e o u v a :=
    ⟨fun h => ap_compat w uv am_refl am_refl (ap_unique w xy h),
      fun h => ap_compat w xy am_refl am_refl (ap_unique w uv h)⟩
  refine ⟨p,u,v,pe,ep,fun z => (k' x y z).trans (Iff.trans ?_ (k' u v z).symm),
    fun z => (l' x y z).trans (Iff.trans ?_ (l' u v z).symm)⟩
  · exact exists_congr fun a => and_congr (same a) Iff.rfl
  exact exists_congr fun a => exists_congr fun _ => exists_congr fun _ =>
    and_congr (same a) Iff.rfl

#print axioms repeat_inverse
#print axioms repeat_label
#print axioms repeat_factor
#print axioms repeat_emit
#print axioms repeat_root
#print axioms repeat_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

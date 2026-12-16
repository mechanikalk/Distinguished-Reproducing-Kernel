import ReturnArithmeticNegation

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}

/-- Swapping the contact arguments changes the negated column.
    The paired opposite supplies the required row. -/
theorem hs_flip_symm (w : rw_marked Q e o f M D P) :
    ∀ x y, po_flip Q o x y → po_flip Q o y x := by
  rintro x y ⟨z,yz,xz⟩
  have p := (an_map w).1
  obtain ⟨t,xt⟩ := p.1.1 x
  exact ⟨t,xt,w.1 _ _ ((p.2.2 xt (an_swap w yz)).mp xz)⟩

theorem hs_flip_ray (w : rw_marked Q e o f M D P)
    (rt : Radial Q k t) (xt : Q x t) :
    ∃ u, Radial (po_flip Q o) k u ∧ po_flip Q o x u := by
  have p := (an_map w).1
  obtain ⟨v,tv⟩ := p.1.1 t
  obtain ⟨u,ru,uv⟩ := (p.1.2.2 tv k).mp (rw_align rt)
  exact ⟨u,(mi_ray w.1 p).mpr ru,t,
    (ag_rows w (am_rev uv) am_refl am_refl).mp (an_swap w tv),xt⟩

theorem hs_flip_quiet (w : rw_marked Q e o f M D P)
    (q : sx_quiet Q k x) : sx_quiet (po_flip Q o) k x := by
  rintro t rt ⟨v,tv,xv⟩
  have p := (an_map w).1
  obtain ⟨u,ru,uv⟩ := (p.1.2.2 tv k).mp (rw_align ((mi_ray w.1 p).mp rt))
  exact q u ru ((mi_col w.1 uv x).mpr xv)

/-- Precompose the old displacement by the intrinsic opposite. This
    leaves the image of zero in place and changes the incoming contact. -/
theorem hs_flip_displacement (w : rw_marked Q e o f M D P) :
    pmx_map (po_flip Q o) (Chain (po_neg Q o) M) ∧
    Chain (po_neg Q o) M o e ∧
    rw_step (po_flip Q o) e f (Chain (po_neg Q o) M) := by
  have p := (an_map w).1
  have m := pmx_join (rs_pair w (ra_origin w) p) w.2.1
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  refine ⟨⟨m.1,m.2.1,?_⟩,⟨o,oo,w.2.2.1⟩,?_⟩
  · intro k x y u v live xu yv same
    exact (mi_parallel w.1 p).mpr
      (m.2.2 (fun z => live ((mi_origin p).mpr z)) xu yv ((mi_parallel w.1 p).mp same))
  rintro x u ⟨z,xz,zu⟩
  rcases w.2.2.2.2.2.2.1 z u zu with ⟨t,rt,ut⟩|⟨ze,h⟩
  · exact .inl (hs_flip_ray w rt ut)
  refine .inr ⟨hs_flip_symm w e x ⟨z,xz,w.1 _ _ ze⟩,?_⟩
  rcases h with rz|⟨t,_,_,rt,ut,_⟩
  · exact .inl ((mi_align w.1 p).mpr ((p.1.2.2 xz e).mpr rz))
  obtain ⟨b,V,d,xb,rb⟩ := rs_turns w (ra_origin w) x
  obtain ⟨s,rs,us⟩ := hs_flip_ray w rt ut
  exact .inr ⟨s,b,V,rs,us,((an_flip w).2.2.2 V).mpr d,xb,(mi_align w.1 p).mpr rb⟩

/-- Each member of a paired motion carries opposites to opposites.
    Consequently its original partner works for the reversed polarity. -/
theorem hs_flip_motion (w : rw_marked Q e o f M D P)
    (h : pmv_pair Q H J) : pmv_pair (po_flip Q o) H J := by
  have p := (an_map w).1
  have back := am_exact w (pmv_swap w.1 h)
  obtain ⟨i,ei⟩ := back.1.1 e
  have ri := (back.1.2.2 ei e).mp am_unit
  refine ⟨(mi_line w.1 p).mpr h.1,(mi_line w.1 p).mpr h.2.1,?_⟩
  rintro x y u v xu yv ⟨z,yz,xz⟩
  obtain ⟨b,zb⟩ := back.1.1 z
  exact ⟨b,ag_distrib w yz (am_of back ei yv) (am_of back ei zb) (am_zero_right w ri),
    h.2.2 xu zb xz⟩

#print axioms hs_flip_symm
#print axioms hs_flip_ray
#print axioms hs_flip_quiet
#print axioms hs_flip_displacement
#print axioms hs_flip_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

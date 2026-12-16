import SignedFlipMotion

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

/-- If an aligned name meets the marked axis in the flipped relation,
    its opposite meets the old axis. The original period law squares
    that opposite to the unit, and distributivity squares the name too. -/
theorem hs_flip_axis_square (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (ae : po_flip Q o a e) : am_mul Q e o a a e := by
  obtain ⟨b,ab,eb⟩ := hs_flip_symm w a e ae
  have rb := ((an_map w).1.1.2.2 ab e).mp ra
  rcases ra_axis w rb with bo|⟨H,J,h,be⟩
  · exact (ra_origin w e ((bo e).mp (w.1 _ _ eb))).elim
  obtain ⟨c,bc⟩ := h.1.1 b
  have ec := (rt_contact w h be (w.1 _ _ eb)).2.2 be bc
  have bb := am_move w (am_of h be bc) am_refl am_refl (am_rev ec)
  obtain ⟨_,ba,_⟩ := am_total w rb a
  obtain ⟨_,aa,_⟩ := am_total w ra a
  have first := ag_distrib w ab ba bb (am_zero_right w rb)
  have second := ad_right w (an_group w) ab aa ba am_zero_left
  exact am_move w aa am_refl am_refl (an_unique w (an_swap w second) first)

/-- A square in the scalar action fixes the endpoint row. Enlarge the
    motion only by equivalent names to hit the actual marked endpoint. -/
theorem hs_flip_cycle (w : rw_marked Q e o f M D P)
    (h : sc_pair Q H J) (ei : H e i) (ia : H i a)
    (ra : Aligned Q e a) (ae : po_flip Q o a e) :
    ∃ u v, H a u ∧ H u v ∧ SameRow Q v e := by
  obtain ⟨u,au⟩ := h.1.1 a
  obtain ⟨v,uv⟩ := h.1.1 u
  have aa := am_compose w (am_of h ei ia) (am_of h ei au) (am_of h ei uv)
  exact ⟨u,v,au,uv,am_congr w aa (hs_flip_axis_square w ra ae) am_refl am_refl⟩

theorem hs_flip_grid (w : rw_marked Q e o f M D P) :
    rw_grid (po_flip Q o) e o D P := by
  have p := (an_map w).1
  obtain ⟨⟨T,i,j,h,ei,je,ne⟩,grid⟩ := w.2.2.2.2.2.2.2
  refine ⟨⟨T,i,j,hs_flip_motion w h,ei,je,fun r => ne ((mi_rows w.1 p).mp r)⟩,?_⟩
  intro a axis
  have ra := (mi_align w.1 p).mp axis
  rcases grid a ra with z|⟨H,J,k,u,v,hk,ek,ka,eu,kv,uv,_,path⟩
  · exact .inl ((mi_rows w.1 p).mpr z)
  have old := am_exact w hk
  obtain ⟨A,full,extend⟩ := am_full old
  have keep {x y : X} (xy : H x y) : A x y := extend _ _ _ _ xy am_refl am_refl
  refine .inr ⟨A,J,k,u,v,hs_flip_motion w (pmv_of full),keep ek,keep ka,eu,kv,keep uv,?_,?_⟩
  · intro ae
    obtain ⟨b,c,ab,bc,ce⟩ := hs_flip_cycle w old ek ka ra ae
    exact ⟨b,keep ab,extend _ _ _ _ bc am_refl ce⟩
  obtain ⟨b,c,d,z,be,bc,⟨t,ct,tz⟩,da,dz⟩ := path
  exact ⟨b,c,d,z,be,bc,⟨t,keep ct,keep tz⟩,da,dz⟩

/-- The complete marked return condition survives the change of polarity.
    The second axis, turn and phase relation are unchanged. -/
theorem hs_flip_marked (w : rw_marked Q e o f M D P) :
    rw_marked (po_flip Q o) e o f (Chain (po_neg Q o) M) D P := by
  obtain ⟨m,oe,step⟩ := hs_flip_displacement w
  exact ⟨hs_flip_symm w,m,oe,hs_flip_quiet w w.2.2.2.1,
    ((an_flip w).2.2.2 D).mpr w.2.2.2.2.1,w.2.2.2.2.2.1,step,hs_flip_grid w⟩

#print axioms hs_flip_axis_square
#print axioms hs_flip_cycle
#print axioms hs_flip_grid
#print axioms hs_flip_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

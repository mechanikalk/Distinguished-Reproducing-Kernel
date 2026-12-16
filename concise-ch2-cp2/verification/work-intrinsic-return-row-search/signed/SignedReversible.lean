import SignedTransport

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
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

variable {Z : X → X → X → X → Prop}

/-- Restrict the exchange to labels where each side reaches every name.
    This makes the first response and the reverse of its adjoint a pair
    of bijections on rows. -/
def hs_reversible (Q R : X → X → Prop) :=
  ∀ Z, (∀ o, Origin Q o → rpb_test Q o Z) → ∀ x y,
    (∀ u, ∃ v, Z x y v u) → (∀ t, ∃ k, Z y x k t) →
    ∀ v k u t, Z x y v u → Z y x k t → (R u k ↔ R v t)

/-- The opposite side reaching every name gives injectivity. Its
    totality gives single-valuedness. Both statements concern rows. -/
theorem hs_reversible_rows (p : rpb_test Q o Z) (onto : ∀ t, ∃ k, Z y x k t)
    (m : Z x y v u) (n : Z x y a b) : SameRow Q u b ↔ SameRow Q v a := by
  constructor
  · intro h t
    obtain ⟨k,r⟩ := onto t
    exact (p.2.2.2 m r).symm.trans ((h k).trans (p.2.2.2 n r))
  intro h k
  obtain ⟨t,r⟩ := p.1 y x k
  exact (p.2.2.2 m r).trans ((h t).trans (p.2.2.2 n r).symm)

/-- A nonzero reading after one update witnesses regularity of both
    directions. This gives actual preimages, without selecting a map. -/
theorem hs_move_onto (w : rw_marked Q e o f M D P)
    (m : rmv Q e o x y v u) (uy : ap_value Q e o u y d) (nd : ¬ SameRow Q d o) :
    (∀ t, ∃ s, rmv Q e o x y s t) ∧ (∀ t, ∃ s, rmv Q e o y x s t) := by
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨b,yx,_⟩ := ap_total w y x
  obtain ⟨c,vy,_⟩ := ap_total w v y
  have reg : ¬ IntrinsicSum Q e a o := fun ea =>
    nd ((am_zero w (rmv_read w xy ea m vy uy)).mpr (.inl am_refl))
  have back : ¬ IntrinsicSum Q e b o := fun eb =>
    reg ((ag_rows w am_refl (ap_unique w (ap_swap w yx (an_self w eb)) xy) am_refl).mp eb)
  constructor
  · intro t
    obtain ⟨s,h,_⟩ := rmv_regular w xy reg t
    exact ⟨s,h⟩
  intro t
  obtain ⟨s,h,_⟩ := rmv_regular w yx back t
  exact ⟨s,h⟩

/-- Find a direction k with unit evaluation at e and a nonzero
    evaluation at y. If y is perpendicular to e, use e + y. -/
theorem hs_live_direction (w : rw_marked Q e o f M D P) (ny : ¬ SameRow Q y o) :
    ∃ k b, ap_value Q e o e k e ∧ ap_value Q e o y k b ∧ ¬ SameRow Q b o := by
  have g := an_group w
  obtain ⟨a,ye,_⟩ := ap_total w y e
  rcases ro_cases w a with ao|live
  · have yo := ap_compat w ye am_refl am_refl ao
    obtain ⟨k,ey⟩ := g.reversible.toProbeSum.total e y
    obtain ⟨b,yy,_⟩ := ap_total w y y
    have zero := g.reversible.toProbeSum.zero g.origin
    exact ⟨k,b,ah_add_right w (ap_scalar w am_unit) (ap_swap w yo am_star_zero) ey (zero e).2,
      ah_add_right w yo yy ey (zero b).1,fun bo => ny ((ah_anisotropic w yy).mp bo)⟩
  exact ⟨e,a,ap_scalar w am_unit,ye,live⟩

/-- At a nonzero reading a shear suffices to remove the transverse
    component. Its adjoint fixes e. -/
theorem hs_reversible_axis (w : rw_marked Q e o f M D P) (h : hs_reversible Q R)
    (xe : ap_value Q e o x e a) (na : ¬ SameRow Q a o) : R x e ↔ R a e := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨b,xb⟩ := g.reversible.onto x a
  obtain ⟨s,be,_⟩ := ap_total w b e
  obtain ⟨t,as'⟩ := g.reversible.toProbeSum.total a s
  have ae := ap_scalar w xe.1
  have so := g.cancel as' (zero a).2 (ap_unique w (ap_add w xe be xb as') ae)
  obtain ⟨j,rj,_,_,aj,_⟩ := am_inverse w xe.1 na
  obtain ⟨d,jb,_⟩ := am_total w rj b
  have de := ap_linear w (ap_compat w be am_refl am_refl so) jb (am_zero_right w rj)
  obtain ⟨p,ad,_⟩ := am_total w xe.1 d
  have ab := am_move w ad am_refl am_refl (am_rev (am_assoc w aj jb am_one_left ad))
  have l : rmv Q e o d e x a := ⟨a,b,xe,ab,xb⟩
  have r : rmv Q e o e d e e := ⟨o,o,ap_swap w de am_star_zero,am_zero_left,(zero e).2⟩
  obtain ⟨left,right⟩ := hs_move_onto w l ae na
  have test := (rax_admission w).mpr (raq_canonical w)
  exact (h (rmv Q e o) (fun d od => (test d od).1) d e left right x e a e l r).symm

/-- Every nonzero level is connected to its unit-column representative
    using just two reversible exchanges. -/
theorem hs_reversible_reduce (w : rw_marked Q e o f M D P) (h : hs_reversible Q R)
    (xy : ap_value Q e o x y a) (na : ¬ SameRow Q a o) : R x y ↔ R a e := by
  have ny : ¬ SameRow Q y o := fun yo =>
    na (ap_unique w xy (ap_null w ((am_is_zero w).mpr yo) x))
  obtain ⟨k,b,ek,yk,nb⟩ := hs_live_direction w ny
  obtain ⟨d,ed⟩ := (an_group w).reversible.onto e y
  have r : rmv Q e o d k e y := ⟨e,d,ek,am_one_left,ed⟩
  obtain ⟨u,l⟩ := rmv_total w k d x
  obtain ⟨c,ue,_⟩ := ap_total w u e
  have read := ap_compat w ue am_refl am_refl (rmv_adj w l r ue xy)
  obtain ⟨right,left⟩ := hs_move_onto w r yk nb
  have test := (rax_admission w).mpr (raq_canonical w)
  exact (h (rmv Q e o) (fun j oj => (test j oj).1) k d left right x e u y l r).symm.trans
    (hs_reversible_axis w h read na)

#print axioms hs_reversible
#print axioms hs_reversible_rows
#print axioms hs_move_onto
#print axioms hs_live_direction
#print axioms hs_reversible_axis
#print axioms hs_reversible_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

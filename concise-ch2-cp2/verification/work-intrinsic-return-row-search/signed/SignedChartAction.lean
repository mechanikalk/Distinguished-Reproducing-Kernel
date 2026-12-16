import SignedChartChange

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
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Lift v to infinity in the chart based at y. Evaluate the increment
    at (1,x), then discard its component along (1,x). -/
def hs_chart_action (Q : X → X → Prop) (e o : X) (sign : Bool) (x y v u : X) :=
  ∃ s b z g, hs_pair Q e o sign s v e y o ∧ hs_increment Q e o sign y s v e x b z ∧
    am_mul Q e o b x g ∧ IntrinsicSum Q g u z

theorem hs_signed_pair (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign x x') (p : ap_value Q e o x y a) (r : ap_value Q e o x' y b) :
    hs_sign Q o sign a b := by
  cases sign with
  | true => exact ap_unique w (ap_compat w p h am_refl am_refl) r
  | false =>
    obtain ⟨c,s⟩ := (an_group w).reversible.toProbeSum.total a b
    have co := ap_unique w (ap_add w p r h s) (ap_zero w y)
    exact (ag_rows w am_refl am_refl co).mp s

theorem hs_chart_coefficient (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign x x') (rt : hs_sign Q o sign r t)
    (rr : Aligned Q e r) (tx : am_mul Q e o t x d) : am_mul Q e o r x' d := by
  cases sign with
  | true => exact am_move w tx (am_rev rt) h am_refl
  | false =>
    obtain ⟨l,rx,_⟩ := am_total w rr x
    obtain ⟨m,rm,_⟩ := am_total w rr x'
    have ld := ad_right w (an_group w) rt rx tx am_zero_left
    have lm := ag_distrib w h rx rm (am_zero_right w rr)
    exact am_move w rm am_refl am_refl (an_unique w lm ld)

/-- Projecting the seed along the input line gives the label response. -/
theorem hs_chart_seed (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign x x') (hor : hs_pair Q e o sign s v e y o) :
    ∃ p j, am_mul Q e o s x p ∧ hs_label_move Q e x' y v j ∧ IntrinsicSum Q p j v := by
  have g := an_group w
  have rs := (hs_args w hor).1
  obtain ⟨r,vy,_⟩ := ap_total w v y
  obtain ⟨t,rt⟩ := hs_sign_total w sign r
  obtain ⟨m,sm⟩ := g.reversible.toProbeSum.total s t
  have mo := hs_unique w (hs_chart_level w rs vy rt sm) hor
  have st := (ag_rows w am_refl am_refl mo).mp sm
  obtain ⟨p,sx,_⟩ := am_total w rs x
  obtain ⟨d,tx,_⟩ := am_total w (hs_sign_axis w vy.1 rt) x
  have pd := ad_right w g st sx tx am_zero_left
  obtain ⟨j,vd⟩ := g.reversible.toProbeSum.total v d
  exact ⟨p,j,sx,(hs_label_move_iff w).mpr ⟨r,d,vy,hs_chart_coefficient w h rt vy.1 tx,vd⟩,
    az_rotate w pd (an_swap w vd) (g.reversible.toProbeSum.zero g.origin v).1⟩

theorem hs_chart_product (w : rw_marked Q e o f M D P)
    (qs : am_mul Q e o q s b) (sx : am_mul Q e o s x p) (bx : am_mul Q e o b x d) :
    am_mul Q e o q p d := by
  obtain ⟨m,qm,_⟩ := am_total w (ad_axis w qs) p
  exact am_move w qm am_refl am_refl (am_rev (am_assoc w qs sx bx qm))

/-- First obtain the level factor directly from homogeneous geometry.
    No area comparison is needed in this statement or its proof. -/
theorem hs_chart_factor (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign x x') (lev : hs_pair Q e o sign e x e y q) :
    hs_chart_action Q e o sign x y v u ↔
      ∃ j, hs_label_move Q e x' y v j ∧ am_mul Q e o q j u := by
  have rq := hs_axis w lev
  constructor
  · rintro ⟨s,b,z,d,hor,inc,bx,du⟩
    obtain ⟨p,j,sx,mv,pj⟩ := hs_chart_seed w h hor
    obtain ⟨qs,qv⟩ := (hs_increment_iff w lev).mp inc
    have qp := hs_chart_product w qs sx bx
    obtain ⟨l,qj,_⟩ := am_total w rq j
    have lu := (an_group w).cancel (ag_distrib w pj qp qj qv) du am_refl
    exact ⟨j,mv,am_move w qj am_refl am_refl lu⟩
  rintro ⟨j',mv',qu⟩
  obtain ⟨s,hor⟩ := hs_infty_total w sign y v
  obtain ⟨p,j,sx,mv,pj⟩ := hs_chart_seed w h hor
  have eq := rmv_unique w ((hs_label_move_iff w).mp mv) ((hs_label_move_iff w).mp mv')
  have qj := am_move w qu am_refl (am_rev eq) am_refl
  obtain ⟨b,qs,_⟩ := am_total w rq s
  obtain ⟨z,qv,_⟩ := am_total w rq v
  obtain ⟨d,bx,_⟩ := am_total w (am_closed w qs (hs_args w hor).1) x
  exact ⟨s,b,z,d,hor,(hs_increment_iff w lev).mpr ⟨qs,qv⟩,bx,
    ag_distrib w pj (hs_chart_product w qs sx bx) qj qv⟩

theorem hs_chart_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y v : X) :
    ∃ u, hs_chart_action Q e o sign x y v u := by
  obtain ⟨x',h⟩ := hs_sign_total w sign x
  obtain ⟨q,lev⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨j,mv⟩ := rmv_total w x' y v
  obtain ⟨u,qu,_⟩ := am_total w (hs_axis w lev) j
  exact ⟨u,(hs_chart_factor w h lev).mpr ⟨j,(hs_label_move_iff w).mpr mv,qu⟩⟩

theorem hs_chart_boundary (w : rw_marked Q e o f M D P)
    (hor : hs_pair Q e o sign e x e y o) :
    hs_chart_action Q e o sign x y v u ↔ SameRow Q u o := by
  obtain ⟨x',h⟩ := hs_sign_total w sign x
  apply (hs_chart_factor w h hor).trans
  constructor
  · rintro ⟨j,_,mul⟩
    exact am_congr w mul am_zero_left am_refl am_refl
  intro uo
  obtain ⟨j,mv⟩ := rmv_total w x' y v
  exact ⟨j,(hs_label_move_iff w).mpr mv,am_move w am_zero_left am_refl am_refl (am_rev uo)⟩

#print axioms hs_chart_action
#print axioms hs_signed_pair
#print axioms hs_chart_coefficient
#print axioms hs_chart_seed
#print axioms hs_chart_product
#print axioms hs_chart_factor
#print axioms hs_chart_total
#print axioms hs_chart_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

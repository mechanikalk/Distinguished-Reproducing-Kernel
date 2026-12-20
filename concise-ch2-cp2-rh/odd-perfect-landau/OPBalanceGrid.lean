import OPWord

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

/-- The two sums meet on one row, v + b = a + z. -/
def OPBalanceGrid (Q : X → X → Prop) (z a b v : X) : Prop :=
  ∃ t, IntrinsicSum Q v b t ∧ IntrinsicSum Q a z t

theorem op_balance_grid_single (w : rw_marked Q e o f M D P)
    (hx : OPBalanceGrid Q z a b x) (hy : OPBalanceGrid Q z a b y) :
    SameRow Q x y := by
  obtain ⟨u,xb,az⟩ := hx
  obtain ⟨v,yb,az'⟩ := hy
  exact (an_group w).cancel (an_swap w xb) (an_swap w yb) ((an_group w).single az az')

/-- The same displacement in both comparisons gives equality
    after exchanging the second entries. -/
theorem op_balance_grid_swap (w : rw_marked Q e o f M D P)
    (hx : OPBalanceGrid Q z a b x) (hy : OPBalanceGrid Q z c d x) :
    ∃ t, IntrinsicSum Q a d t ∧ IntrinsicSum Q c b t := by
  obtain ⟨u,xb,az⟩ := hx
  obtain ⟨v,xd,cz⟩ := hy
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨t,ad⟩ := plus a d
  obtain ⟨k,cb⟩ := plus c b
  obtain ⟨s,vb⟩ := plus v b
  have du := az_rotate w (an_swap w xd) xb vb
  have zt := az_rotate w (an_swap w az) ad (an_swap w du)
  have zk := az_rotate w (an_swap w cz) cb vb
  exact ⟨t,ad,(ag_rows w am_refl am_refl (law.cancel zk zt am_refl)).mp cb⟩

/-- Add the two copies of the first comparison and then the
    other two comparisons. Exchanging columns puts the resulting
    sums against the same entries, so their rows agree. -/
theorem op_balance_grid_lift (w : rw_marked Q e o f M D P)
    (hx : OPBalanceGrid Q z a b x) (hy : OPBalanceGrid Q z c d y)
    (hv : OPBalanceGrid Q z g h v)
    (aa : IntrinsicSum Q a a i) (bb : IntrinsicSum Q b b j)
    (cg : IntrinsicSum Q c g k) (dh : IntrinsicSum Q d h l)
    (il : IntrinsicSum Q i l m) (kj : IntrinsicSum Q k j m) :
    ∃ t, IntrinsicSum Q x x t ∧ IntrinsicSum Q y v t := by
  obtain ⟨p,xb,az⟩ := hx
  obtain ⟨q,yd,cz⟩ := hy
  obtain ⟨r,vh,gz⟩ := hv
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,xx⟩ := plus x x
  obtain ⟨u,yv⟩ := plus y v
  obtain ⟨n,zz⟩ := plus z z
  obtain ⟨s,pp⟩ := plus p p
  obtain ⟨w',qr⟩ := plus q r
  have first : OPBalanceGrid Q j t n i :=
    ⟨s,op_grid_add w az az pp aa zz,op_grid_add w xb xb pp xx bb⟩
  have cross : OPBalanceGrid Q j k l i := ⟨m,il,kj⟩
  have left : OPBalanceGrid Q n k l t := op_balance_grid_swap w first cross
  have right : OPBalanceGrid Q n k l u :=
    ⟨w',op_grid_add w yd vh qr yv dh,op_grid_add w cz gz qr cg zz⟩
  exact ⟨t,xx,(ag_rows w am_refl am_refl (op_balance_grid_single w right left)).mp yv⟩

#print axioms OPBalanceGrid
#print axioms op_balance_grid_single
#print axioms op_balance_grid_swap
#print axioms op_balance_grid_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

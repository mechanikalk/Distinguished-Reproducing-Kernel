import HKRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b h x y : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- The output itself must be an input of the same relation. -/
def HKNext (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HTAction Q e o F R U V ∧ ∃ W, HTAction Q e o F R V W

/-- Two continuing outputs can be tested against one another.
    Agreement on those two inputs makes the whole paired gap vanish. -/
theorem hk_single (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (uv : HKNext Q e o F R U V) (uy : HKNext Q e o F R U Y) : HKSame Q e o I V Y := by
  obtain ⟨W,vw⟩ := uv.2
  obtain ⟨Z,yz⟩ := uy.2
  have rv := (ht_symmetric w idx vw).1
  have ry := (ht_symmetric w idx yz).1
  have agree := (ht_domain w idx uv.1 ry).mp uy.1
  obtain ⟨a,vv⟩ := ht_pair_total w idx rv rv
  obtain ⟨b,yy⟩ := ht_pair_total w idx ry ry
  obtain ⟨c,vy⟩ := ht_pair_total w idx rv ry
  obtain ⟨d,yv⟩ := ht_pair_total w idx ry rv
  have ad := agree V W vw a d vv yv
  have cb := agree Y Z yz c b vy yy
  obtain ⟨s,t,_,diag,cross,gap,_,test⟩ := hk_pair_gap w idx vv yy vy yv
  have grp := an_group w
  have st := grp.single ((ag_rows w ad (am_rev cb) am_refl).mp diag) (an_swap w cross)
  exact test.mp (grp.cancel gap (grp.reversible.toProbeSum.zero (ra_origin w) t).2 st)

/-- An arbitrary valid presentation of the same two weighted tables
    is also an output, even without a continuation. -/
theorem hk_replace (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (uv : HTAction Q e o F R U V) (ry : HTValid Q e Y)
    (same : HKSame Q e o I V Y) : HTAction Q e o F R U Y :=
  (ht_domain w idx uv ry).mpr (fun _ _ _ _ _ => hk_pair_change w idx same)

/-- Multiplying the two weights suffices to scale a whole paired
    reading. The tables themselves stay unchanged. -/
theorem hk_scale (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ha : am_mul Q e o h V.1.1 a) (hb : am_mul Q e o h V.2.1 b)
    (vw : HTPair Q e o F V W x)
    (zw : HTPair Q e o F ((a,V.1.2),(b,V.2.2)) W y) : am_mul Q e o h x y := by
  obtain ⟨p,q,low,high,pq⟩ := vw
  obtain ⟨_,_,low',high',sum⟩ := zw
  have rh := ad_axis w ha
  obtain ⟨_,hp,_⟩ := am_total w rh p
  obtain ⟨_,hq,_⟩ := am_total w rh q
  obtain ⟨_,hx,_⟩ := am_total w rh x
  have first := ht_read_single w idx (ht_read_scale (φ:=V.1.2) w ha low hp) low'
  have second := ht_read_single w idx (ht_read_scale (φ:=V.2.2) w hb high hq) high'
  have eq := (an_group w).single
    ((ag_rows w first second am_refl).mp (ag_distrib w pq hp hq hx)) sum
  exact am_move w hx am_refl am_refl eq

/-- Every old eigenpair continues at its actual output, also at zero.
    Test the scaled output against the entire original action. -/
theorem hk_continue (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HTEigen Q e o F R h U V) : HKNext Q e o F R U V := by
  obtain ⟨ru,rv,compare⟩ := ht_symmetric w idx ev.1
  have rh := am_star_axis w (ht_real w idx ev)
  obtain ⟨a,ha,_⟩ := am_total w rh V.1.1
  obtain ⟨b,hb,_⟩ := am_total w rh V.2.1
  refine ⟨ev.1,((a,V.1.2),(b,V.2.2)),(ht_self w idx).mpr
    ⟨rv,⟨am_closed w ha rv.1,am_closed w hb rv.2⟩,?_⟩⟩
  intro W Y wy x y zw vy
  obtain ⟨rw,ry,_⟩ := ht_symmetric w idx wy
  obtain ⟨p,vw⟩ := ht_pair_total w idx rv rw
  obtain ⟨q,uy⟩ := ht_pair_total w idx ru ry
  exact am_congr w (hk_scale w idx ha hb vw zw) (ev.2.2 Y ry q y uy vy)
    am_refl (compare W Y wy p q vw uy)

#print axioms HKNext
#print axioms hk_single
#print axioms hk_replace
#print axioms hk_scale
#print axioms hk_continue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

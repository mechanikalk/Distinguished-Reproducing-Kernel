import RHPencil
import RHLattice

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

theorem pencil_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (one : PencilCross Q e o f sign E A B C F x y z t r)
    (two : PencilCross Q e o f sign E A B C F x y z t s) : r = s := by
  obtain ⟨_,_,_,_,au,bv,cy,fz,read⟩ := one
  obtain ⟨_,_,_,_,det,_⟩ := id read
  exact cross_unique w pin read ((pencil_at w pin det.1 au bv cy fz).mp two)

theorem chart_minor (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (m : hp_minor Q e o a b c d r) : hp_det Q e o (e,o,o) (o,a,b) (o,c,d) r := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have vol : hp_det Q e o (o,a,b) (o,c,d) (e,o,o) r :=
    ⟨⟨am_null w,ra,rb⟩,⟨am_null w,rc,rd⟩,⟨am_unit,am_null w,am_null w⟩,(r,o,o),
      ⟨m,⟨o,o,am_zero_right w rb,am_zero_left,oo⟩,⟨o,o,am_zero_left,am_zero_right w ra,oo⟩⟩,
      r,o,o,o,am_one_left,am_zero_left,am_zero_left,oo,(zero r).2⟩
  exact hp_rotate_det w (hp_rotate_det w vol)

/-- A fixed three-point frame realizes every scalar as the fourth
    point varies. The denominator is minus one, even for r=0 or r=1. -/
theorem cross_chart (w : rw_marked Q e o f M D P) (rr : Aligned Q e r) :
    LineCross Q e o (hp_det Q e o) (e,o,o) (o,o,e) (o,e,o) (o,r,e) (o,e,e) r := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨n,en,_⟩ := group.inverse e
  obtain ⟨rn₀,nn⟩ := an_axis w en
  obtain ⟨s,rn,_⟩ := am_total w rr n
  exact ⟨r,n,n,e,
    chart_minor w rr am_unit (am_null w) am_unit ⟨r,o,am_one_right w rr,am_one_left,(zero r).1⟩,
    chart_minor w am_unit am_unit am_unit (am_null w) ⟨o,e,am_one_left,am_one_left,en⟩,
    chart_minor w rr am_unit am_unit (am_null w) ⟨o,e,am_zero_right w rr,am_one_left,en⟩,
    chart_minor w am_unit am_unit (am_null w) am_unit ⟨e,o,am_one_left,am_one_left,(zero e).1⟩,
    s,n,rn,am_one_right w rn₀,nn,rn⟩

/-- Read the conjugate graph on the same four vectors for either sign.
    The inputs here use no adjoint to choose the fourth point. -/
theorem pencil_chart (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) (sign : Bool)
    (rr : Aligned Q e r) (rf : IntrinsicSum Q r f z) (ef : IntrinsicSum Q e f t) :
    PencilCross Q e o f sign (e,o,o) (o,o,e) (o,e,o) (o,r,e) (o,e,e) f e z t s ↔
      am_star Q e o r s := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  have pp : hs_pair Q e o sign e o e o e :=
    ⟨e,e,o,o,am_star_one,am_one_left,ap_null w (ra_origin w) o,zz,(zero e).2⟩
  have pa (x : X) : hs_pair Q e o sign e o o x o :=
    hs_swap w (a:=o) (x:=x) (b:=e) (y:=o)
      ⟨e,o,o,o,am_star_one,am_zero_left,ap_null w (ra_origin w) x,zz,(zero o).2⟩ am_star_zero
  have ep : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have ax : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  have by' : hp_coords Q e o f (o,e,o) e :=
    ⟨⟨am_null w,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have cz : hp_coords Q e o f (o,r,e) z :=
    ⟨⟨am_null w,rr,am_unit⟩,f,am_one_left,rf⟩
  have ft : hp_coords Q e o f (o,e,e) t :=
    ⟨⟨am_null w,am_unit,am_unit⟩,f,am_one_left,ef⟩
  have get {i : X} (ri : am_star Q e o r i) := (pencil_conjugate w pin ep pp (am_one_live w)
    ax by' cz ft (pa f) (pa e) (pa z) (pa t) ri).mp (cross_chart w rr)
  refine ⟨?_,get⟩
  intro h
  obtain ⟨i,_,ri,_⟩ := am_star_total w rr
  have eq := pencil_unique w pin h (get ri)
  subst s
  exact ri

theorem pencil_turn (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∃ i j z t, Turn Q e o i ∧ ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧
      LineCross Q e o (hp_det Q e o) (e,o,o) (o,o,e) (o,e,o) (o,i,e) (o,e,e) i ∧
      ∀ sign s, PencilCross Q e o f sign (e,o,o) (o,o,e) (o,e,o) (o,i,e) (o,e,e) f e z t s ↔
        s = j := by
  have group := an_group w
  obtain ⟨n,en,_⟩ := group.inverse e
  obtain ⟨i,j,_,ie,ii,_,_,_,ne,ij,sum,_⟩ := an_quarter w en
  obtain ⟨z,add⟩ := group.reversible.toProbeSum.total i f
  obtain ⟨t,ef⟩ := group.reversible.toProbeSum.total e f
  have ri := ad_axis w ie
  refine ⟨i,j,z,t,⟨n,en,ii⟩,ne,sum,cross_chart w ri,?_⟩
  intro sign s
  refine (pencil_chart w pin sign ri add ef).trans ⟨fun h =>
    pin (rw_exact pin (am_star_axis w (am_star_rev w ij))) (am_star_congr w h ij am_refl),?_⟩
  rintro rfl
  exact ij

#print axioms pencil_unique
#print axioms chart_minor
#print axioms cross_chart
#print axioms pencil_chart
#print axioms pencil_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

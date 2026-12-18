import RHChartDensity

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- A candidate weight is evaluated by internal iteration. It makes no
    reference to a determinant, an orbit height or a preferred count. -/
def WeightAt (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (k x y a : X) :=
  ∃ b, K x y b ∧ rpow_at Q e o b k a

theorem weight_single (w : rw_marked Q e o f M D P)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (h : WeightAt Q e o K k x y a) (g : WeightAt Q e o K k x y b) : SameRow Q a b := by
  obtain ⟨_,ha,pa⟩ := h
  obtain ⟨_,hb,pb⟩ := g
  exact rpow_congr w pa pb (single _ _ _ _ ha hb) am_refl

theorem weight_add (w : rw_marked Q e o f M D P)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (h : WeightAt Q e o K k x y a) (g : WeightAt Q e o K l x y b)
    (kl : IntrinsicSum Q k l m) :
    WeightAt Q e o K m x y c ↔ am_mul Q e o a b c := by
  obtain ⟨i,ha,pa⟩ := h
  obtain ⟨j,hb,pb⟩ := g
  have test := rpow_add_iff w pa (rpow_base w pb (single _ _ _ _ hb ha)) kl (z:=c)
  refine ⟨?_,fun p => ⟨i,ha,test.mpr p⟩⟩
  rintro ⟨_,hc,pc⟩
  exact test.mp (rpow_base w pc (single _ _ _ _ hc ha))

theorem weight_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c)
    (rx : Aligned Q e x) : rpow_at Q e o x c z ↔ hs_cube Q e o x z := by
  obtain ⟨t,xx,_⟩ := am_total w rx x
  have sq := rpow_succ (rpow_one w rx) two xx
  refine ⟨fun p => ⟨t,xx,(rpow_step w sq three).mp p⟩,?_⟩
  rintro ⟨_,h,j⟩
  exact rpow_succ (rpow_succ (rpow_one w rx) two h) three j

/-- The unscaled columns already have area D. Scaling each column
    separately advances the power index once per column. -/
theorem column_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c)
    (base : hs_pair Q e o sign e x e y d) :
    PlaneDet Q e o f (ChartBack Q e o sign x y) z ↔ rpow_at Q e o d c z := by
  have rd := hs_axis w base
  obtain ⟨t,dd,_⟩ := am_total w rd d
  have power := rpow_succ (rpow_one w rd) two dd
  constructor
  · rintro ⟨p,q,⟨_,u,first,eu,up⟩,⟨_,v,second,fv,vq⟩,pq⟩
    obtain ⟨a,dt,_⟩ := am_total w rd t
    have pv := wa_scale w (tilt_basis w base eu fv)
      (am_move w up (hs_unique w first base) am_refl am_refl) dd
    have az := wa_unique w (area_scale_right w pv
      (am_move w vq (hs_unique w second base) am_refl am_refl) dt) pq
    exact rpow_succ power three (am_move w dt am_refl am_refl az)
  intro pz
  obtain ⟨u,eu⟩ := tilt_total w sign x y e
  obtain ⟨v,fv⟩ := tilt_total w sign x y f
  obtain ⟨p,up,_⟩ := am_total w rd u
  obtain ⟨q,vq,_⟩ := am_total w rd v
  exact ⟨p,q,⟨d,u,base,eu,up⟩,⟨d,v,base,fv,vq⟩,
    area_scale_right w (wa_scale w (tilt_basis w base eu fv) up dd) vq
      ((rpow_step w power three).mp pz)⟩

/-- Compare one trial power to the area of the two transported columns.
    Its base is the signed pair reading at the unit, derived as 1+1. -/
theorem determinant_exponent (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c) (k : X) :
    (∃ a, PlaneDet Q e o f (ChartBack Q e o true e e) a ∧
      WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a) ↔ k = c := by
  have h : hs_pair Q e o true e e e e b :=
    (hs_affine w).mpr ⟨e,e,ap_scalar w am_unit,am_refl,two⟩
  have rb := hs_axis w h
  constructor
  · rintro ⟨a,det,x,hx,xk⟩
    have bk := rpow_base w xk (hs_unique w hx h)
    have bc := (column_power w two three h).mp det
    exact pin (rw_exact pin (an_sum_axis w rb am_unit three))
      ((rpow_faithful w two bk bc).mp am_refl)
  intro eq
  cases eq
  obtain ⟨a,_,ba,_⟩ := rpow_total w rb (rc_succ (rc_succ (count_one w) two) three)
  exact ⟨a,(column_power w two three h).mpr ba,b,h,ba⟩

/-- A single weight works at every mixed pair, with the partner
    interpreted by a reciprocal on the same recovered axis. -/
theorem weight_faces (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c) (x y z : X) :
    (K x y z ↔ WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) c x y z) ∧
    (L x y z ↔ ∃ a, WeightAt Q e o (fun i j => hs_pair Q e o false e i e j) c x y a ∧
      ac_recip Q e o a z) := by
  constructor
  · refine Iff.trans ((k' x y z).trans (hs_compact w)) ⟨?_,?_⟩
    · rintro ⟨d,h,g⟩
      exact ⟨d,h,(weight_three w two three (hs_axis w h)).mpr g⟩
    rintro ⟨d,h,g⟩
    exact ⟨d,h,(weight_three w two three (hs_axis w h)).mp g⟩
  refine Iff.trans ((l' x y z).trans (hs_partner w)) ⟨?_,?_⟩
  · rintro ⟨d,a,h,g,inv⟩
    exact ⟨a,⟨d,h,(weight_three w two three (hs_axis w h)).mpr g⟩,inv⟩
  rintro ⟨a,⟨d,h,g⟩,inv⟩
  exact ⟨d,a,h,(weight_three w two three (hs_axis w h)).mp g,inv⟩

#print axioms WeightAt
#print axioms weight_single
#print axioms weight_add
#print axioms weight_three
#print axioms column_power
#print axioms determinant_exponent
#print axioms weight_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

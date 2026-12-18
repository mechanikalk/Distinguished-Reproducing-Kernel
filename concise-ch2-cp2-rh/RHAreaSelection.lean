import RHWeightPower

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

/-- The construction uses a determinant and the zero convention only. -/
def AreaCompact (Q : X → X → Prop) (e o f x y : X) :=
  PlaneDet Q e o f (ChartBack Q e o true x y)

def AreaPartner (Q : X → X → Prop) (e o f x y a : X) :=
  ∃ b, PlaneDet Q e o f (ChartBack Q e o false x y) b ∧ ac_recip Q e o b a

theorem area_weight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) (three : IntrinsicSum Q b e c) (sign : Bool) (x y z : X) :
    PlaneDet Q e o f (ChartBack Q e o sign x y) z ↔
      WeightAt Q e o (fun i j => hs_pair Q e o sign e i e j) c x y z := by
  constructor
  · intro det
    obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
    exact ⟨d,base,(column_power w two three base).mp det⟩
  rintro ⟨_,base,power⟩
  exact (column_power w two three base).mpr power

def AreaSelection (Q : X → X → Prop) (e o f : X) :=
  ∃ b c, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧ rc_count Q e o c ∧
    (∀ k, (∃ a, AreaCompact Q e o f e e a ∧
      WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a) ↔ k = c) ∧
    ∀ x y z,
      (AreaCompact Q e o f x y z ↔
        WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) c x y z) ∧
      (AreaPartner Q e o f x y z ↔ ∃ a,
        WeightAt Q e o (fun i j => hs_pair Q e o false e i e j) c x y a ∧ ac_recip Q e o a z)

theorem area_selection (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    AreaSelection Q e o f := by
  obtain ⟨b,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,three⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨b,c,two,three,rc_succ (rc_succ (count_one w) two) three,
    determinant_exponent w pin two three,?_⟩
  intro x y z
  have test := area_weight w two three false x y
  refine ⟨area_weight w two three true x y z,?_,?_⟩
  · rintro ⟨a,h,g⟩
    exact ⟨a,(test a).mp h,g⟩
  rintro ⟨a,h,g⟩
  exact ⟨a,(test a).mpr h,g⟩

/-- Derive the power and both tables before comparing to a kernel solution. -/
theorem area_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f, Origin Q o ∧ AreaSelection Q e o f := by
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  exact ⟨e,o,f,ra_origin w,area_selection w pin⟩

theorem area_agreement (w : rw_marked Q e o f M D P) :
    Agree (AreaCompact Q e o f) (ac_compact Q e o) ∧
      Agree (AreaPartner Q e o f) (ac_partner Q e o) := by
  constructor
  · intro x y a
    refine Iff.trans ?_ (hs_compact w).symm
    constructor
    · intro det
      obtain ⟨d,h⟩ := hs_total w true am_unit am_unit x y
      exact ⟨d,h,(back_det w h).mp det⟩
    rintro ⟨d,h,cube⟩
    exact (back_det w h).mpr cube
  intro x y a
  refine Iff.trans ?_ (hs_partner w).symm
  constructor
  · rintro ⟨c,det,inv⟩
    obtain ⟨d,h⟩ := hs_total w false am_unit am_unit x y
    exact ⟨d,c,h,(back_det w h).mp det,inv⟩
  rintro ⟨d,c,h,cube,inv⟩
  exact ⟨c,(back_det w h).mpr cube,inv⟩

#print axioms AreaCompact
#print axioms AreaPartner
#print axioms area_weight
#print axioms AreaSelection
#print axioms area_selection
#print axioms area_from_datum
#print axioms area_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

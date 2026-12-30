import RHChartUnit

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The squared radius cancels in the sum of the two affine diagonals.
    The negative diagonal may vanish. -/
theorem signed_diagonal_sum (w : rw_marked Q e o f M D P)
    (pos : hs_pair Q e o true e x e x a) (neg : hs_pair Q e o false e x e x b)
    (two : IntrinsicSum Q e e t) : IntrinsicSum Q a b t := by
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨plus,minus⟩ := shell_equations (p:=a) (m:=b) w xx
  exact an_swap w (az_rotate w (minus.mp neg) (an_swap w (plus.mp pos)) two)

/-- Independent lifts can agree in magnitude at one move only at unit
    magnitude. Adding their diagonal identities gives twice the unit. -/
theorem common_factor (w : rw_marked Q e o f M D P)
    (H : hs_preserves Q e o true R) (G : hs_preserves Q e o false S)
    (one : ChartLift Q e o R x y i) (two : ChartLift Q e o S x y j)
    (ni : NormAt Q e o i n) (nj : NormAt Q e o j n) : SameRow Q n e := by
  obtain ⟨a,px⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨b,mx⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨c,py⟩ := hs_total w true am_unit am_unit y y
  obtain ⟨d,my⟩ := hs_total w false am_unit am_unit y y
  have nc := lift_diagonal w H one px py ni
  have nd := lift_diagonal w G two mx my nj
  obtain ⟨t,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have ne := am_one_right w (ad_axis w nc)
  obtain ⟨_,nt,_⟩ := am_total w (ad_axis w nc) t
  have sum := ag_distrib w (signed_diagonal_sum w py my ee) nc nd nt
  exact ri_half_unique w (ag_distrib w ee ne ne nt) ee
    ((an_group w).single sum (signed_diagonal_sum w px mx ee))

/-- The common move is realized by a single action on both tables.
    The original two lifts need only agree on this one move and norm. -/
theorem common_factor_action (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (H : hs_preserves Q e o true R) (G : hs_preserves Q e o false S)
    (one : ChartLift Q e o R x y i) (two : ChartLift Q e o S x y j)
    (ni : NormAt Q e o i n) (nj : NormAt Q e o j n) :
    SameRow Q n e ∧ ∃ T, TableAction K T ∧ TableAction L T ∧ T x y := by
  have eq := common_factor w H G one two ni nj
  obtain ⟨k,ik,prod⟩ := ni
  have unit : NormAt Q e o i e := ⟨k,ik,am_move w prod am_refl am_refl eq⟩
  obtain ⟨_,xx,_⟩ := ap_total w x x
  exact ⟨eq,(shell_orbit w k' l' xx).2.1.mp (phase_pair w H unit one one xx)⟩

/-- The two homogeneous actions and their phases may be chosen independently. -/
def PairedMove (Q : X → X → Prop) (e o x y : X) :=
  ∃ R S i j n, hs_defined Q e R ∧ hs_defined Q e S ∧
    hs_preserves Q e o true R ∧ hs_preserves Q e o false S ∧
    ChartLift Q e o R x y i ∧ ChartLift Q e o S x y j ∧
    NormAt Q e o i n ∧ NormAt Q e o j n

theorem paired_move_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PairedMove Q e o x y ↔ ∃ T, TableAction K T ∧ TableAction L T ∧ T x y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,H,G,one,two,ni,nj⟩
    exact (common_factor_action w k' l' H G one two ni nj).2
  rintro ⟨T,act,_,xy⟩
  obtain ⟨all,_,law,test⟩ := unit_lift w k' act
  have hit : ChartLift Q e o (hs_extend Q e (SameRow Q) T) x y e :=
    ⟨am_one_live w,(e,y),(test x y).mpr xy,am_one_left,am_one_left⟩
  have unit : NormAt Q e o e e := ⟨e,am_star_one,am_one_left⟩
  exact ⟨_,_,e,e,e,all,all,law true,law false,hit,hit,unit,unit⟩

#print axioms signed_diagonal_sum
#print axioms common_factor
#print axioms common_factor_action
#print axioms PairedMove
#print axioms paired_move_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

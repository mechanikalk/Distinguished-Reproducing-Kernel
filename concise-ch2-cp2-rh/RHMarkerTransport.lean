import RHMarkerFactors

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

variable {H J : X}

/-- Both signs can move the first marker to the second. The magnitudes
    are calculated from those motions and may be different. -/
theorem marker_motions (w : rw_marked Q e o f M D P)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J) :
    ∃ R S i j p m, hs_defined Q e R ∧ hs_defined Q e S ∧
      hs_preserves Q e o true R ∧ hs_preserves Q e o false S ∧
      ChartLift Q e o R x y i ∧ ChartLift Q e o S x y j ∧
      NormAt Q e o i p ∧ NormAt Q e o j m := by
  obtain ⟨⟨R,hr,pr,i,one⟩,neg⟩ := signed_orbit w x y
  obtain ⟨S,hs,ms,j,two⟩ := (neg first.1).mp second.1
  obtain ⟨p,ni⟩ := scalar_norm w (chart_factor_axis w one)
  obtain ⟨m,nj⟩ := scalar_norm w (chart_factor_axis w two)
  exact ⟨R,S,i,j,p,m,hr,hs,pr,ms,one,two,ni,nj⟩

/-- The squared scale of each motion is unique, even though the
    homogeneous isometry and the endpoint phase need not be. -/
theorem marker_factor_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (second : EnergyMarker Q e o h y s J)
    (hr : hs_preserves Q e o sign R) (hs : hs_preserves Q e o sign S)
    (one : ChartLift Q e o R x y i) (two : ChartLift Q e o S x y j)
    (ni : NormAt Q e o i p) (nj : NormAt Q e o j m) : p = m := by
  obtain ⟨a,px⟩ := hs_total w sign am_unit am_unit x x
  obtain ⟨b,py⟩ := hs_total w sign am_unit am_unit y y
  have pb := lift_diagonal w hr one px py ni
  have mb := lift_diagonal w hs two px py nj
  exact pin (rw_exact pin (ad_axis w mb)) ((am_cancel w (marker_denominator w second py).2
    (aq_comm w pb (hs_axis w py)) (aq_comm w mb (hs_axis w py))).mpr am_refl)

theorem marker_transport (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J)
    (plus : hs_preserves Q e o true R) (minus : hs_preserves Q e o false S)
    (one : ChartLift Q e o R x y i) (two : ChartLift Q e o S x y j)
    (ni : NormAt Q e o i p) (nj : NormAt Q e o j m) :
    ((∃ l, IntrinsicSum Q p l m ∧ ro_real_square Q e o l) ↔
      ∃ a, IntrinsicSum Q J a H ∧ ro_real_square Q e o a) ∧
    (p = m ↔ H = J) ∧ (p = m ↔ PairedMove Q e o x y) ∧
    (p = m ↔ p = e ∧ m = e) ∧
    ∀ sign, p = m ↔ DensityMatch Q e o f sign x y y := by
  obtain ⟨le,same⟩ := factor_order w first second plus minus one two ni nj
  obtain ⟨energy,action,_⟩ := marker_orbit w pin k' l' first second
  have rm : Aligned Q e m := by
    obtain ⟨_,star,prod⟩ := nj
    exact am_closed w prod (am_star_axis w (am_star_rev w star))
  have pm : p = m ↔ t = s := by
    constructor
    · intro eq
      subst m
      exact pin (rw_exact pin second.2.1.1) (same.mp am_refl)
    intro eq
    subst s
    exact pin (rw_exact pin rm)
      (same.mpr am_refl)
  refine ⟨le,pm.trans energy.symm,pm.trans (action.symm.trans (paired_move_iff w k' l').symm),
    ⟨?_,fun eq => eq.1.trans eq.2.symm⟩,fun sign =>
      pm.trans (marker_density w pin k' l' first second sign).2.1.symm⟩
  intro eq
  subst m
  have pe := pin (rw_exact pin am_unit) (common_factor w plus minus one two ni nj)
  exact ⟨pe,pe⟩

#print axioms marker_motions
#print axioms marker_factor_unique
#print axioms marker_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

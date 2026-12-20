import ThermalWindowFit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Four successive choices of a measured step, with an independent
    endpoint in each slot. The indices are those of the two paired
    reports. The end of the combined range has no prescribed value. -/
def WindowBox (Q : X → X → Prop) (e o v u a b c d h : X) : Prop :=
  RankRange Q e o (RankPair Q e o
    (RankPair Q e o (WindowRank Q e o v u a) (WindowRank Q e o v u b))
    (RankPair Q e o (WindowRank Q e o v u c) (WindowRank Q e o v u d))) h

/-- Compare the very same three ranges for a trial pair. Every
    count representative is allowed, and the two trial values
    need not be positive. -/
theorem thermal_window_unique (w : rw_marked Q e o f M D P)
    (den : WindowBox Q e o v u a b c d h)
    (full : WindowBox Q e o v u e e e e g)
    (gap : WindowBox Q e o v u x x y y k)
    (hn : am_mul Q e o h N g) (hz : am_mul Q e o h Z k) :
    ∀ N' Z', (∃ h' g' k', WindowBox Q e o v u a b c d h' ∧
      WindowBox Q e o v u e e e e g' ∧ WindowBox Q e o v u x x y y k' ∧
      am_mul Q e o h' N' g' ∧ am_mul Q e o h' Z' k') ↔ SameRow Q N' N ∧ SameRow Q Z' Z := by
  intro N' Z'
  constructor
  · rintro ⟨h',g',k',other,whole,small,hN,hZ⟩
    have eq := thermal_range_unique w other den
    exact ⟨(am_cancel w den.2.1.2 (am_move w hN eq am_refl
      (thermal_range_unique w whole full)) hn).mpr am_refl,
      (am_cancel w den.2.1.2 (am_move w hZ eq am_refl
        (thermal_range_unique w small gap)) hz).mpr am_refl⟩
  rintro ⟨n,z⟩
  exact ⟨h,g,k,den,full,gap,am_move w hn am_refl (am_rev n) am_refl,
    am_move w hz am_refl (am_rev z) am_refl⟩

/-- Pairing each of two windows with itself squares their
    product. The definition of WindowBox supplies no sizes. -/
theorem thermal_window_square (w : rw_marked Q e o f M D P)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (rx : SpanReach Q e o v x) (ry : SpanReach Q e o v y)
    (ca : rc_count Q e o a) (pa : ro_positive Q e o a) (ua : am_mul Q e o u a x)
    (cb : rc_count Q e o b) (pb : ro_positive Q e o b) (ub : am_mul Q e o u b y)
    (box : WindowBox Q e o v u x x y y k) :
    ∃ j, am_mul Q e o a b j ∧ am_mul Q e o j j k := by
  have left : RankRange Q e o (WindowRank Q e o v u x) a :=
    ⟨ca,pa,fun _ => thermal_window_rank w vu pu rx ca ua⟩
  have right : RankRange Q e o (WindowRank Q e o v u y) b :=
    ⟨cb,pb,fun _ => thermal_window_rank w vu pu ry cb ub⟩
  obtain ⟨A,aa,_⟩ := am_total w (am_star_axis w (rc_self w ca)) a
  obtain ⟨B,bb,_⟩ := am_total w (am_star_axis w (rc_self w cb)) b
  obtain ⟨j,ab,_⟩ := am_total w (ad_axis w aa) b
  have first := (thermal_range_pair w left left aa).2.2
  have last := (thermal_range_pair w right right bb).2.2
  obtain ⟨_,prod,_⟩ := am_total w (am_star_axis w (rc_self w first.1)) B
  have final := (thermal_range_pair w first last prod).2.2
  exact ⟨j,ab,aq_quad w aa bb ab ab
    (am_move w prod am_refl am_refl (thermal_range_unique w final box))⟩

#print axioms WindowBox
#print axioms thermal_window_unique
#print axioms thermal_window_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

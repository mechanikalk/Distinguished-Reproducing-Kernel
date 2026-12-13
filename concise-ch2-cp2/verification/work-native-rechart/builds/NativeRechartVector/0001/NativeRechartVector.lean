import NativeTransposeDual
import NativeRechartBalance
import NativeRechartContact

/-! A nonzero compact form gives one balance law for both the point and the transported directions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o) (h : Projective.form Q e true x y a)
  (na : ¬ Origin Q a) (s : ProjectiveScale Q e a u x)
include p h na s

theorem chart_balance (w z : X) :
    (∃ b t, ReadPair Q e o u y b ∧ PointScale Q e o b z t ∧ PointShift Q o w t z) ↔
      ProjectiveScale Q e a w z := by
  obtain ⟨_,xy,add⟩ := h
  obtain ⟨b,rb,uy,_⟩ := pair_value p u y
  obtain ⟨_,ab⟩ := p.product s.1 rb
  have r := (point_scale p _ _ _).mpr s
  rcases r with ⟨eq,_⟩|⟨_,m,mo,ma,mx⟩
  · exact (na (eq.symm ▸ p.origin)).elim
  obtain rfl := pair_unique p xy (pair_left p m mo ma mx uy ab)
  have k := scale_balance p ab ((p.incidence.projective_plus p.moves _ _ _).mp add) na w z
  refine ⟨?_,fun g => ?_⟩
  · rintro ⟨_,_,v,sc,sh⟩
    obtain rfl := pair_unique p uy ((read_pair p _ _ _).mp v)
    exact k.mp ⟨_,sc,sh⟩
  obtain ⟨_,sc,sh⟩ := k.mpr g
  exact ⟨_,_,(read_pair p _ _ _).mpr uy,sc,sh⟩

theorem scaled_value_law : ChartValue Q e o x y u :=
  (chart_balance p h na s _ _).mpr s

theorem scaled_vector (w z : X) : ChartVector Q e o x y u w z ↔ Relay Q e x y w z := by
  constructor
  · rintro ⟨_,_,_,_,_,wy,sc,sh,uy,m,t⟩
    exact ⟨_,_,(deflect_iff p).mpr ⟨_,_,(read_pair p _ _ _).mp wy,
      (point_scale p _ _ _).mp sc,(point_shift p _ _ _).mp sh⟩,
      form_follow p h,(chart_balance p h na s _ _).mp ⟨_,_,uy,m,t⟩⟩
  rintro ⟨_,_,d,g,r⟩
  obtain ⟨_,_,_,single⟩ := form_value p true x y
  obtain rfl := (single _ h).trans (single _ (follow_form p g)).symm
  obtain ⟨_,_,wy,sc,sh⟩ := (deflect_iff p).mp d
  obtain ⟨_,_,uy,m,t⟩ := (chart_balance p h na s _ _).mpr r
  exact ⟨_,_,_,_,_,(read_pair p _ _ _).mpr wy,(point_scale p _ _ _).mpr sc,
    (point_shift p _ _ _).mpr sh,uy,m,t⟩

#print axioms chart_balance
#print axioms scaled_value_law
#print axioms scaled_vector
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

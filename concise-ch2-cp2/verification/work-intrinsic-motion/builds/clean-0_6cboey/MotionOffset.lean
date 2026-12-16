import MotionRecombine

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- Two samples can always be tested in one chart with both images
   away from the origin. At most one offset fails for each sample. -/
theorem shared_shift (r : ReturnsAt K e f o)
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y) :
    let P := Links K
    ∃ c a b, Radial P e c ∧ Projective.plus P e c x a ∧ Projective.plus P e c y b ∧
      ¬Origin P a ∧ ¬Origin P b := by
  intro P
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨_,v,_,rv,_,ve⟩ := d.1.geometry.anchor
  have vo : v≠o := fun eq => p.origin e (eq ▸ ve)
  have eo : e≠o := fun eq => p.unit (eq.symm ▸ p.origin)
  have vn : v≠e := fun eq => Polar.clean p d.1.geometry.anchor e (eq ▸ ve)
  have avoid (z t : X) (rz : Radial P e z) (rt : Radial P e t) :
      ∃ c, Radial P e c ∧ c≠z ∧ c≠t := by
    have ro : Radial P e o := zero_axis p.origin
    have re : Radial P e e := .inl rfl
    rcases axis_decision p ro rz with oz|oz
    · subst z
      rcases axis_decision p re rt with et|et
      · exact ⟨v,rv,vo,fun eq => vn (eq.trans et.symm)⟩
      exact ⟨e,re,eo,et⟩
    rcases axis_decision p ro rt with ot|ot
    · subst t
      rcases axis_decision p re rz with ez|ez
      · exact ⟨v,rv,fun eq => vn (eq.trans ez.symm),vo⟩
      exact ⟨e,re,ez,eo⟩
    exact ⟨o,ro,oz,ot⟩
  obtain ⟨z,sz⟩ := ops.solve p.origin rx (zero_axis p.origin)
  obtain ⟨t,st⟩ := ops.solve p.origin ry (zero_axis p.origin)
  obtain ⟨c,rc,cz,ct⟩ := avoid z t ((plus _ _ _).mpr sz).2.1 ((plus _ _ _).mpr st).2.1
  obtain ⟨a,ha⟩ := ops.sum_exists p.origin rc rx
  obtain ⟨b,hb⟩ := ops.sum_exists p.origin rc ry
  refine ⟨c,a,b,rc,(plus _ _ _).mpr ha,(plus _ _ _).mpr hb,?_,?_⟩
  · intro zero
    obtain rfl := p.pin zero
    exact cz (ops.cancel p.origin (ops.commute p.origin ha) sz)
  intro zero
  obtain rfl := p.pin zero
  exact ct (ops.cancel p.origin (ops.commute p.origin hb) st)

theorem shift_pair (r : ReturnsAt K e f o) (g : Projective.plus (Links K) e c x a)
    (na : ¬Origin (Links K) a) : ∃ M N, LinkedPair K M N ∧ M e a :=
  ((datum_axis_orbit r.datum).1 a ((r.spine.aligned_axis a).mpr (((r.spine.incidence.projective_plus r.spine.moves _ _ _).mp g).1))).resolve_left
    (fun eq => na (eq.symm ▸ r.spine.origin))

#print axioms shared_shift
#print axioms shift_pair
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

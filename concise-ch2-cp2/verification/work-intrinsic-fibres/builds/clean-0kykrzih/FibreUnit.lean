import FibreMeet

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

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A constant graph at any axial point is fast and live. Comparing its
   endpoints only needs an emission at each mark, so we need no generator. -/
theorem constant_alone_iff (m₀ : Mobile Q e f i) (rx : Radial Q e x) :
    (∀ z, Intersects Q e (Basis.Still Q e x) z → z=x) ↔ Continuity.Separated Q e f := by
  have p := m₀.panel
  have live := Basis.still_live Q e x
  have fast : FastGraph Q e (Basis.Still Q e x) := by
    obtain ⟨a,ha⟩ := m₀.tests.origin
    have zero : Flow.SquareNorm Q e a a :=
      (skew_norm_iff p _ _).mpr ⟨a,p.mark_fixed (.zero ha),p.mul_zero (zero_axis ha) ha⟩
    rintro _ _ _ _ _ _ _ _ y z ⟨_,hy⟩ ⟨_,hz⟩ k plus
    subst y z
    exact ⟨a,a,a,e,(p.plus_iff _ _ _).mpr (p.moves.plus_zero rx ha),zero,
      (p.times_iff _ _ _).mpr (p.drawing_comm (p.mul_zero plus.2.2.1 ha)),
      pos_unit m₀,(p.plus_iff _ _ _).mpr (p.moves.commute ha (p.moves.plus_zero (.inl rfl) ha))⟩
  have hit : Intersects Q e (Basis.Still Q e x) x := by
    rintro j mj _ ⟨_,rfl⟩
    obtain ⟨_,rad,_⟩ := radius_exists m₀ mj
    exact ⟨_,_,rad,.inl rfl,.inl rfl⟩
  refine ⟨fun alone => sight_separated m₀ fast live ⟨x,hit,alone⟩,?_⟩
  intro sep z hz
  have lim := (intersection_iff m₀ fast live).mp hz
  exact endpoint_equal m₀ sep (map_end_axis m₀ live fast lim) rx lim
    ((intersection_iff m₀ fast live).mp hit) (fun _ mj => ⟨x,⟨mj,rfl⟩,⟨mj,rfl⟩⟩)

/- Equality in a constant graph lifts because the centre of the graph
   lies on the marked ray and therefore has just one flag above it. -/
theorem flag_alone_iff (d : DualTests Q e f o) (y : Flag Q e f) (ry : Radial Q e y.point) :
    let p := d.1.geometry.spine
    (∀ z, Intersects Q e (Basis.Still Q e y.point) z → z=y.point) ↔
      Continuity.Separated (FlagPlane Q e f) (east p) (north p) := by
  intro p
  have lft := flag_lift p
  let R := FlagPlane Q e f
  have radial := (lft.radial_iff (k:=east p) (.inl rfl) y).mpr ry
  have graph (n z : Flag Q e f) :
      Basis.Still R (east p) y n z ↔ Basis.Still Q e y.point n.point z.point :=
    and_congr (lift_mark_iff lft p (ae:=east p) rfl n)
      ⟨congrArg Flag.point,fun eq => (lft.single ry eq.symm).symm⟩
  have axis : ∀ n z, Mark Q e n → Basis.Still Q e y.point n z → Radial Q e z :=
    fun _ _ _ v => v.2.symm ▸ ry
  have meet := lift_intersects_iff lft p (ae:=east p) rfl graph axis
  apply Iff.trans _ (constant_alone_iff (twin_mobile (flag_tests d) (flag_twin d)) radial)
  constructor
  · intro one z hz
    exact (lft.single ry (one _ ((meet z).mp hz)).symm).symm
  intro one z hz
  obtain ⟨a,rfl⟩ := lft.onto z
  exact congrArg Flag.point (one a ((meet a).mpr hz))

theorem unit_alone_iff (d : DualTests Q e f o) :
    let p := d.1.geometry.spine
    (∀ z, Intersects Q e (Basis.Still Q e e) z → z=e) ↔
      Continuity.Separated (FlagPlane Q e f) (east p) (north p) :=
  flag_alone_iff d (east d.1.geometry.spine) (.inl rfl)

#print axioms constant_alone_iff
#print axioms flag_alone_iff
#print axioms unit_alone_iff
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State


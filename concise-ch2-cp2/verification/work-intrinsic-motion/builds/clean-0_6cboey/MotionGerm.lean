import ReflectEntry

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

/- The comparison's paired motions preserve membership in every
   neighbourhood of the origin taken together. No modulus, scalar,
   separation or uniqueness assertion is supplied to the test. -/
def GermInvariant (K : X → X → X → Prop) (e o : X) :=
  let P := Links K
  ∀ M N, LinkedPair K M N → ∀ x y, M x y →
    (∀ t, Flow.Positive P e t → Flow.Ball P e o x t) →
    ∀ t, Flow.Positive P e t → Flow.Ball P e o y t

theorem germ_small (d : DualTests Q e f o) (u : Flag Q e f) :
    let p := d.1.geometry.spine
    (∀ t, Flow.Positive Q e t → Flow.Ball Q e o u.point t) ↔
      Continuity.Small (FlagPlane Q e f) (east p) (north p) u := by
  intro p
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have pos := lift_positive_iff l p (ae:=east p) rfl
  have ball (t : Flag Q e f) := lift_ball_iff l p (ae:=east p) rfl
    (center p) u t (zero_axis p.origin)
  constructor
  · intro g t pt
    exact (still_ball m (flag_spine p).origin pt).mp ((ball t).mpr (g _ ((pos t).mp pt)))
  intro sm t pt
  obtain ⟨v,rfl⟩ := l.onto t
  have pv := (pos v).mpr pt
  exact (ball v).mp ((still_ball m (flag_spine p).origin pv).mpr (sm _ pv))

theorem unit_not_small (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i) :
    ¬ Continuity.Small Q e f e := by
  intro sm
  have ne : NormGraph Q e f e e :=
    ⟨_,adjoint_conjugate p anc (adjoint_unit p),p.unit_left (.inl rfl)⟩
  obtain ⟨_,ph,h2⟩ := pos_half m (pos_unit m)
  have he := norm_pos_step p anc m ph h2
  exact he.2 (norm_antisymm p ((norm_test p anc _ _).mp he.1)
    (norm_bound_le p anc ne (sm _ ph)))

/- A nonzero point in all the balls could be carried back to the
   unit, where a single half-unit bound is already impossible. -/
theorem germ_iff (r : ReturnsAt K e f o) :
    GermInvariant K e o ↔
      ∀ z, Intersects (Links K) e (Basis.Still (Links K) e e) z → z=e := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  apply Iff.trans _ (unit_alone_iff d).symm
  constructor
  · intro g u sm
    obtain ⟨_,_,nu,_⟩ := sm _ (pos_unit m)
    have ru := (l.radial_iff (k:=east p) (.inl rfl) u).mp (norm_input nu)
    apply (l.origin u).mpr
    rcases (datum_axis_orbit r.datum).1 u.point ((p.aligned_axis _).mpr ru) with eq|hit
    · exact eq.symm ▸ p.origin
    obtain ⟨M,N,pair,back⟩ := pair_back hit
    have near := g M N pair u.point e back ((germ_small d u).mpr sm)
    exact (unit_not_small (flag_spine p) (flag_tests d).1.geometry.anchor m
      ((germ_small d (east p)).mp near)).elim
  intro sep M N pair x y move near t _
  obtain ⟨u,rfl⟩ := l.onto x
  have origin := (l.origin u).mp (sep u ((germ_small d u).mp near))
  exact .inl (p.pin ((pair.zero move).mp origin)).symm

#print axioms GermInvariant
#print axioms germ_small
#print axioms unit_not_small
#print axioms germ_iff
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

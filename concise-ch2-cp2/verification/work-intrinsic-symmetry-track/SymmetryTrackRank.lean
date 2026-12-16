import SymmetryTrackAlternation


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Even before recovering the pairing, a triangle of three
    mutually silent live points through e rules out every return
    length at e. -/
theorem sx_obstruction (h : sx_env Q e o)
    (nf : ¬ Origin Q f) (nz : ¬ Origin Q z) (ef : sx_quiet Q e f)
    (fz : sx_quiet Q f z) (ez : sx_quiet Q e z) : ¬ sx_return Q e :=
  fun r => (sx_reverse h.1 h.2.2.1 h.2.2.2.1 ez nz).2
    (sx_shorten h.1 h.2.2.1 (sx_mark h) h.2.2.2.1 r nf ef fz)

/-- Every live point has a live perpendicular. A common
    perpendicular to such a pair must be the origin. -/
theorem sx_rank (st : Start Q e f o) (nx : ¬ Origin Q x) :
    (∃ y, ¬ Origin Q y ∧ Projective.pairing Q e x y o) ∧
    ∀ y z, ¬ Origin Q y → Projective.pairing Q e x y o →
      Projective.pairing Q e y z o → Projective.pairing Q e x z o → z=o := by
  have p := (start_iff.mp st).realizes.spine
  obtain ⟨y,ny,xy,_⟩ := (sn_cycle st x x nx).mpr ⟨_,.inl rfl,fun _ => Iff.rfl⟩
  refine ⟨⟨y,ny,(sx_perp p nx).mp xy⟩,?_⟩
  intro u z nu xu uz xz
  have xz' := (sn_cycle st x z nx).mp ⟨u,nu,(sx_perp p nx).mpr xu,(sx_perp p nu).mpr uz⟩
  apply p.pin
  intro t zt
  have nz : ¬ Origin Q z := fun hz => hz t zt
  exact sx_irreflexive p nx (sx_same_ray p nx nz xz' ((sx_perp p nz).mpr (square_zero_flip p xz)))

/-- Both coordinates are obtained from incidence. They classify
    rows, with no appeal to equality of arbitrary functions. -/
theorem sx_plane (h : sx_env Q e o) (one : rl_once Q e o) (r : sx_return Q e) :
    ∃ f, Start Q e f o ∧ ¬ Origin Q f ∧ sx_quiet Q e f ∧
      (∀ x, ∃ a b, Grid Q e f a b x) ∧
      (∀ a b, Radial Q e a → Radial Q e b → ∃ x, Grid Q e f a b x) ∧
      (∀ a b c d x y, Grid Q e f a b x → Grid Q e f c d y →
        (SameRow Q x y ↔ a=c ∧ b=d)) ∧
      (∀ x, ¬ Origin Q x → ∃ y, ¬ Origin Q y ∧ Projective.pairing Q e x y o) ∧
      ∀ x y z, ¬ Origin Q x → ¬ Origin Q y → Projective.pairing Q e x y o →
        Projective.pairing Q e y z o → Projective.pairing Q e x z o → z=o := by
  obtain ⟨f,st⟩ := sx_recover h one r
  have p := (start_iff.mp st).realizes.spine
  have sil : sx_quiet Q e f := fun t rt k => p.origin t ((p.high t rt).mpr k)
  refine ⟨f,st,p.upright,sil,p.cover,fun _ _ => p.incidence.make p.moves,?_,
    fun _ nx => (sx_rank st nx).1,fun _ _ _ nx => (sx_rank st nx).2 _ _⟩
  intro a b c d x y gx gy
  refine ⟨p.incidence.coords p.moves gx gy,?_⟩
  rintro ⟨rfl,rfl⟩
  exact p.labels gx gy

#print axioms sx_obstruction
#print axioms sx_rank
#print axioms sx_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

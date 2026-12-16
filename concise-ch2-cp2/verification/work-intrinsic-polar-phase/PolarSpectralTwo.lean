import PolarSpectralDirections

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle RowsTurn
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- The common nonzero fixed directions of the centralizer are exactly
    two orthogonal lines. Their only intersection is the origin. -/
theorem polar_spectral_two (law : ReturnsAt K e f o) (roots : CentreRoots K) :
    let Q := Links K
    let A := Cycle.Plane Q e f o
    let line := fun u x => ∃ a, ProjectiveScale Q e a u x
    ∃ u v, ¬ Origin Q u ∧ ¬ Origin Q v ∧ Projective.pairing Q e u v o ∧
      (∀ x, line u x → line v x → Origin Q x) ∧
      ∀ x, ¬ Origin Q x →
        ((∀ D : X → X → Prop, Transport K D →
          (∀ a b c d, D a c → D b d → A a b → A c d) →
          ∀ z, D x z → Aligned Q x z) ↔ line u x ∨ line v x) := by
  intro Q A line
  obtain ⟨p,_,ab,_⟩ := geometry law
  obtain ⟨i,j,h⟩ := (Cycle.roots law).mpr roots
  have ij := ((Cycle.output_iff law).mp h).1
  obtain ⟨u,gu⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.1
  obtain ⟨v,gv⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.radial
  have uu : line u u := by
    obtain ⟨_,_,_,sc,_⟩ := (polar_spectral_fix p u v).1
    exact ⟨_,sc⟩
  have uv := (ray_polarity law (reversed law h) gv gu u).mpr uu
  refine ⟨u,v,live_axis p gu,live_axis p gv,uv,?_,?_⟩
  · rintro x ⟨_,sx⟩ ⟨_,tx⟩
    exact lines_disjoint law h gu gv sx tx
  intro x nx
  refine (polar_spectral_direction law nx).symm.trans ?_
  constructor
  · rintro ⟨y,xy,ar⟩
    obtain ⟨k,sc⟩ := (rows_turn_zero_iff p ab nx).mp ar
    rcases ((Cycle.orientations law h).2 k).mp (scalar_of_ray law nx xy sc) with ki|kj
    · exact .inl ((ray_line law h gu x).mp ⟨y,xy,ki ▸ sc⟩)
    exact .inr ((ray_line law (reversed law h) gv x).mp ⟨y,xy,kj ▸ sc⟩)
  rintro (sx|tx)
  · obtain ⟨y,xy,sc⟩ := (ray_line law h gu x).mpr sx
    exact ⟨y,xy,(rows_turn_zero_iff p ab nx).mpr ⟨i,sc⟩⟩
  obtain ⟨y,xy,sc⟩ := (ray_line law (reversed law h) gv x).mpr tx
  exact ⟨y,xy,(rows_turn_zero_iff p ab nx).mpr ⟨j,sc⟩⟩

/-- No nonzero direction can be fixed by the whole table group.
    Exchange takes each invariant line of the turn to its orthogonal
    complement, so retaining both invariances on one line is impossible. -/
theorem polar_spectral_not_all (law : ReturnsAt K e f o)
    (nx : ¬ Origin (Links K) x) :
    ¬ (∀ D : X → X → Prop, Transport K D → ∀ z, D x z → Aligned (Links K) x z) := by
  intro fixed
  have p := law.spine
  obtain ⟨y,xy⟩ := Cycle.plane_total p x
  obtain ⟨z,xz⟩ := Cycle.exchange_total p x
  have th : Transport K (Cycle.Exchange (Links K) e f) :=
    ⟨Cycle.exchange_total p,(Cycle.reflection law).2.1,
      fun a b t => Cycle.exchange_table law a b t⟩
  obtain ⟨_,sy⟩ := along_scale p nx (fixed _ (rows_turn_transport law) _ xy)
  obtain ⟨_,sz⟩ := along_scale p nx (fixed _ th _ xz)
  have perp := (eigen_perp law nx xy sy xz).1
  have zz := scale_pairing_left p sz perp (p.times_zero_right sz.1)
  exact nx (((Transport.links th).origin xz).mpr (diagonal_null p zz))

#print axioms polar_spectral_two
#print axioms polar_spectral_not_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral

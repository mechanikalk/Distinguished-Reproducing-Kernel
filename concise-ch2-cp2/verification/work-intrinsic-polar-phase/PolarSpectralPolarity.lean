import PolarSpectralAction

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

/-- All compact and negative comparisons can be read through either
    argument of the projector. -/
theorem polar_spectral_tables (law : ReturnsAt K e f o) (h : Cycle.OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v)
    (px : polar_spectral_project (Links K) e u v x a)
    (py : polar_spectral_project (Links K) e u v y b) (t : X) :
    (K a y t ↔ K x b t) ∧
    (Dual (Links K) e false a y t ↔ Dual (Links K) e false x b t) := by
  obtain ⟨_,_,_,ag⟩ := geometry law
  have shift (s : Bool) : Dual (Links K) e s a y t ↔ Dual (Links K) e s x b t :=
    exists_congr fun _ => and_congr
      (exists_congr fun z => and_congr (polar_spectral_self law h gu gv px py z) Iff.rfl) Iff.rfl
  exact ⟨(ag _ _ _).trans ((shift true).trans (ag _ _ _).symm),shift false⟩

/-- If an adjoint relation kills a pencil, all images are perpendicular
    to its direction. Only compact zeros enter the adjoint test. -/
theorem polar_spectral_silent (law : ReturnsAt K e f o)
    (adj : ∀ x y a b, D x a → H y b → (K a y o ↔ K x b o))
    (ker : ∀ t, Radial (Links K) z t → H t o) (dx : D x a) :
    Projective.pairing (Links K) e a z o := by
  have p := law.spine
  apply Reproduction.silent_pair p
  intro t rad hit
  have xo := (adj _ _ _ _ dx (ker t rad)).mp ((compact_link law).mpr hit)
  exact p.origin x (p.symmetric ((compact_link law).mp xo))

/-- One step in a nonzero image suffices. The two adjoint
    relations need neither a total domain nor idempotence. -/
theorem polar_spectral_local (law : ReturnsAt K e f o)
    (adj : ∀ x y a b, D x a → H y b → (K a y o ↔ K x b o))
    (nz : ¬ Origin (Links K) z) (ker : ∀ t, Radial (Links K) z t → H t o)
    (dx : D x a) (dy : D y b) (na : ¬ Origin (Links K) a)
    (ab : Cycle.Plane (Links K) e f o a b) : CentreRoots K := by
  have p := law.spine
  have az := polar_spectral_silent law adj ker dx
  have bz := polar_spectral_silent law adj ker dy
  have line := p.common_silent nz na (axes_probe p nz (pair_zero_left p z) az)
    (axes_probe p nz (pair_zero_left p z) bz)
  obtain ⟨_,sc⟩ := along_scale p na line
  exact (Cycle.roots law).mp ⟨_,scalar_of_ray law na ab sc⟩

/-- A proper self-adjoint relation commuting with the quarter-turn
    selects the phase. The only table test is polarity at the origin.
    The reverse implication supplies a total relation. -/
theorem polar_spectral_polarity (law : ReturnsAt K e f o) :
    let Q := Links K
    let A := Cycle.Plane Q e f o
    CentreRoots K ↔ ∃ D : X → X → Prop,
      (∀ x, ∃ a, D x a) ∧
      (∀ x y a b, D x a → D y b → (K a y o ↔ K x b o)) ∧
      (∀ x y a b, D x a → A x y → A a b → D y b) ∧
      (∃ x a, D x a ∧ ¬ Origin Q a) ∧
      ∃ z, ¬ Origin Q z ∧ ∀ t, Radial Q z t → D t o := by
  intro Q A
  have p := law.spine
  constructor
  · intro roots
    obtain ⟨i,j,h⟩ := (Cycle.roots law).mpr roots
    have ij := ((Cycle.output_iff law).mp h).1
    obtain ⟨u,gu⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.1
    obtain ⟨v,gv⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.radial
    refine ⟨polar_spectral_project Q e u v,polar_spectral_total law h gu gv,
      fun _ _ _ _ px py => (polar_spectral_tables law h gu gv px py o).1,
      fun _ _ _ _ px tx ty => (polar_spectral_commute law h gu gv px tx ty).1,
      ⟨u,u,(polar_spectral_fix p u v).1,live_axis p gu⟩,v,live_axis p gv,?_⟩
    intro t rt
    obtain ⟨_,sc⟩ := radial_scale p (live_axis p gv) rt
    exact (polar_spectral_range p sc u).2
  rintro ⟨D,_,adj,comm,⟨x,a,dx,na⟩,z,nz,ker⟩
  obtain ⟨y,xy⟩ := Cycle.plane_total p x
  obtain ⟨b,ab⟩ := Cycle.plane_total p a
  exact polar_spectral_local law adj nz ker dx (comm x y a b dx xy ab) na ab

#print axioms polar_spectral_tables
#print axioms polar_spectral_silent
#print axioms polar_spectral_local
#print axioms polar_spectral_polarity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral

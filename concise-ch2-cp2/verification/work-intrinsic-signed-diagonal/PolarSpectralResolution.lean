import PolarSpectralSymmetry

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

/-- One half of an ordered resolution. All equations on outputs
    use equality of incidence rows, allowing repeated labels. -/
def polar_spectral_laws (K : X → X → X → Prop) (e f o u v i : X) : Prop :=
  let Q := Links K
  let P := polar_spectral_project Q e u v
  let N := polar_spectral_project Q e v u
  let A := Cycle.Plane Q e f o
  let H := Cycle.Exchange Q e f
  (∀ x, ∃ a, P x a) ∧
  (∀ x a b, P x a → P x b → SameRow Q a b) ∧
  (∀ x a, P x a → P a a ∧ N a o) ∧
  (∀ x y a b t, P x a → P y b → (Projective.pairing Q e a y t ↔ Projective.pairing Q e x b t)) ∧
  (∀ x a b, P x a → N x b → IntrinsicSum Q a b x ∧ Projective.pairing Q e a b o) ∧
  (∀ x y a b, P x a → H x y → H a b → N y b) ∧
  (∀ x y a b, P x a → A x y → A a b → P y b ∧ ProjectiveScale Q e i a b) ∧
  (∀ x y z a b c d, P x a → P y b → P z c → IntrinsicSum Q x y z →
    IntrinsicSum Q a b d → SameRow Q c d) ∧
  ∀ x y a b t d, P x a → P y b → ProjectiveScale Q e t x y →
    ProjectiveScale Q e t a d → SameRow Q b d

theorem polar_spectral_build (law : ReturnsAt K e f o) (h : Cycle.OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v) :
    polar_spectral_laws K e f o u v i :=
  ⟨polar_spectral_total law h gu gv,
    fun _ _ _ => polar_spectral_unique law h gu gv,
    fun _ _ => polar_spectral_idem law.spine,
    fun _ _ _ _ t px py => polar_spectral_self law h gu gv px py t,
    fun _ _ _ => polar_spectral_resolution law h gu gv,
    fun _ _ _ _ => polar_spectral_exchange law h gu gv,
    fun _ _ _ _ => polar_spectral_commute law h gu gv,
    fun _ _ _ _ _ _ _ => polar_spectral_add law h gu gv,
    fun _ _ _ _ _ _ => polar_spectral_scale law h gu gv⟩

/-- A single live invariant direction is equivalent to two complementary
    linear self-adjoint projectors exchanged by the reflection. Their
    eigenvalues are opposite adjoints. The reverse uses only the first
    image and its evolution, without assuming the phase equation. -/
theorem polar_spectral_split_iff (law : ReturnsAt K e f o) :
    let Q := Links K
    (∃ x y, ¬ Origin Q x ∧ Cycle.Plane Q e f o x y ∧ Area Q e f x y o) ↔
      ∃ u v i j, ¬ Origin Q u ∧ ¬ Origin Q v ∧ i ≠ j ∧
        Adjoint Q e f i j ∧ Plus Q e f i j o ∧
        polar_spectral_laws K e f o u v i ∧ polar_spectral_laws K e f o v u j := by
  intro Q
  have p := law.spine
  refine (rows_turn_spatial_iff law).symm.trans ?_
  constructor
  · intro roots
    obtain ⟨i,j,h⟩ := (Cycle.roots law).mpr roots
    obtain ⟨ij,_,opp⟩ := (Cycle.output_iff law).mp h
    obtain ⟨u,gu⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.1
    obtain ⟨v,gv⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.radial
    exact ⟨u,v,i,j,live_axis p gu,live_axis p gv,(Cycle.orientations law h).1,ij,opp,
      polar_spectral_build law h gu gv,polar_spectral_build law (reversed law h) gv gu⟩
  rintro ⟨u,v,i,j,nu,_,_,_,_,⟨_,_,_,_,_,_,comm,_⟩,_⟩
  obtain ⟨y,uy⟩ := Cycle.plane_total p u
  have sc := (comm _ _ _ _ (polar_spectral_fix p u v).1 uy uy).2
  exact (Cycle.roots law).mp ⟨_,scalar_of_ray law nu uy sc⟩

#print axioms polar_spectral_laws
#print axioms polar_spectral_build
#print axioms polar_spectral_split_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral

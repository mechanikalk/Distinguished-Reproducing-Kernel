import ReturnNextRoots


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

/-- The totalized reciprocal is injective even at the pole.
    Both cubes vanish if their common reciprocal vanishes. -/
theorem nx_reciprocal (p : Spine Q e f o)
    (g : (Origin Q u ∧ Origin Q z) ∨ Projective.inverse Q e u z)
    (l : (Origin Q v ∧ Origin Q z) ∨ Projective.inverse Q e v z) : u=v := by
  have mul := p.incidence.projective_times p.moves
  rcases g with ⟨gu,gz⟩|uz
  · rcases l with ⟨lv,_⟩|vz
    · exact (p.pin gu).trans (p.pin lv).symm
    exact (Temperature.live_right p ((mul _ _ _).mp vz) p.unit gz).elim
  have g' := (mul _ _ _).mp uz
  have nz := Temperature.live_right p g' p.unit
  rcases l with ⟨_,lz⟩|vz
  · exact (nz lz).elim
  exact p.cancel_right nz g' ((mul _ _ _).mp vz)

/-- Cubing alone need not be injective. Take the norm first and
    cancel only the cubes of the two fixed magnitudes. -/
theorem nx_norm (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (ax : Adjoint Q e f a x) (by' : Adjoint Q e f b y)
    (ca : Cube Q e a z) (cb : Cube Q e b z) :
    ∃ t, Times Q e f a x t ∧ Times Q e f b y t := by
  obtain ⟨_,au⟩ := p.product ax.radial ax.1
  obtain ⟨_,bv⟩ := p.product by'.radial by'.1
  obtain ⟨_,_,last⟩ := id ca
  have rz := product_axis ((p.incidence.projective_times p.moves _ _ _).mp last)
  obtain ⟨_,zz⟩ := adjoint_exists p rz
  obtain ⟨_,norm⟩ := p.product rz zz.1
  have eq := fixed_cubic p anc ab (ax.product p (ax.reverse p) au au)
    (by'.product p (by'.reverse p) bv bv) (Range.cube_magnitude p ab ca ax au zz norm)
      (Range.cube_magnitude p ab cb by' bv zz norm)
  exact ⟨_,eq ▸ au,bv⟩

/-- A shared reading on either side supplies the common squared
    magnitude of the two signed forms before cubing. -/
theorem nx_magnitudes (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (s : Bool) (l : Dual Q e s x y z) (g : Dual Q e s u v z) :
    ∃ a b c d t, Projective.form Q e s x y a ∧ Projective.form Q e s y x b ∧
      Projective.form Q e s u v c ∧ Projective.form Q e s v u d ∧
      Times Q e f a b t ∧ Times Q e f c d t := by
  obtain ⟨a,fa,la⟩ := l
  obtain ⟨c,fc,gc⟩ := g
  obtain ⟨b,_,fb,_⟩ := form_value p s y x
  obtain ⟨d,_,fd,_⟩ := form_value p s v u
  have cubes : ∃ w, Cube Q e a w ∧ Cube Q e c w := by
    cases s
    · change ∃ w, Cube Q e a w ∧ ((Origin Q w ∧ Origin Q z) ∨ Projective.inverse Q e w z) at la
      change ∃ w, Cube Q e c w ∧ ((Origin Q w ∧ Origin Q z) ∨ Projective.inverse Q e w z) at gc
      obtain ⟨_,ca,ra⟩ := la
      obtain ⟨_,cc,rc⟩ := gc
      exact ⟨_,nx_reciprocal p ra rc ▸ ca,cc⟩
    exact ⟨z,la,gc⟩
  obtain ⟨_,ca,cc⟩ := cubes
  obtain ⟨t,eq⟩ := nx_norm p anc ab (form_hermitian p fa fb) (form_hermitian p fc fd) ca cc
  exact ⟨a,b,c,d,t,fa,fb,fc,fd,eq⟩

#print axioms nx_reciprocal
#print axioms nx_norm
#print axioms nx_magnitudes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

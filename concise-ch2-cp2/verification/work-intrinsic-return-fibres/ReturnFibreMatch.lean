import ReturnFibreSkew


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

/-- The norm of a skew value can already be matched to the diagonal
    height of a live endpoint using progress alone. -/
theorem fr_match (r : ReturnsAt K e f o) :
    let Q := Links K
    fr_progress K e f o ↔
      ∃ i j c x, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
        Projective.form Q e true x x c ∧ x≠o := by
  intro Q
  obtain ⟨p,anc,_,_⟩ := geometry r
  constructor
  · intro progress
    obtain ⟨i,j,c,l,ad,sign,ij,sl,el⟩ := positive_large r ((fr_progress_iff r).mp progress)
    obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sl
    rcases ca_origin r x with eq|live
    · subst x
      obtain ⟨_,_,_,one⟩ := pair_value p o o
      obtain rfl := (one _ xx).trans (one _ (origin_pair p o)).symm
      have op := Seed.moves p.incidence p.moves
      obtain rfl := op.single p.origin el (op.plus_zero (show Radial Q e e from .inl rfl) p.origin)
      have prod := (ordered_full r).mp ((Cycle.roots r).mp
        ⟨_,_,(Cycle.output_iff r).mpr ⟨ad,ij,sign⟩⟩)
      obtain ⟨_,_,_,_,_,a,b,d,h,n,_⟩ := (fr_normal r).mp prod
      exact ⟨_,_,_,_,a,b,d,h,n⟩
    exact ⟨i,j,c,x,ad,sign,ij,⟨l,xx,(p.incidence.projective_plus p.moves _ _ _).mpr el⟩,live⟩
  rintro ⟨i,j,c,x,ad,sign,ij,⟨_,xx,el⟩,_⟩
  have nc := norm_sum_live p (unit_square p) (diagonal_square p anc xx) p.unit
    ((p.incidence.projective_plus p.moves _ _ _).mp el)
  exact (fr_skew r).mpr ⟨i,j,ad,sign,
    (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ij) nc).1⟩

#print axioms fr_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

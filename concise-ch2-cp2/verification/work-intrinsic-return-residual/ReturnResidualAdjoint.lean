import ReturnResidualOpposite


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

/-- At the unit contact the two product orders coincide. The
    antipode is central, and its live right factor can be cancelled. -/
theorem rs_swap_contact (p : Spine Q e f o) (anc : Anchor Q e)
    (xy : Times Q e f x y u) (yx : Times Q e f y x v) (hit : Q e u) : Q e v := by
  obtain ⟨_,z,neg⟩ := (anchor_edge p.incidence p.moves anc (product_axis xy)).mp hit
  obtain rfl := p.pin z
  have nu : ¬ Origin Q u := fun bad => bad _ (p.symmetric hit)
  have ny := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr xy) nu).2
  obtain ⟨_,uy⟩ := p.product (product_axis xy) (product_axes xy).2
  have vy := p.associate yx xy (rs_minus p neg uy)
  exact (p.cancel_right ny uy vy) ▸ hit

/-- The two legs of a paired motion already encode an adjoint pair.
    This uses order reversal only at the unit contact. -/
theorem rs_adjoint (p : Spine Q e f o) (anc : Anchor Q e) (m : sc_pair Q M N)
    (ea : M e a) (be : N b e) : Adjoint Q e f a b := by
  have ra := (p.aligned_axis a).mp (m.1.aligned ea)
  have rb := (p.aligned_axis b).mp ((m.2.1.2.2 be e).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  apply (adjoint_iff p ra rb).mpr
  intro t v ta
  obtain ⟨u,tu⟩ := m.1.1 t
  have at' := sc_product p m ea (product_axes ta).1 tu
  constructor
  · intro bt
    exact rs_swap_contact p anc at' ta (p.symmetric ((m.2.2 tu be).mp (p.symmetric bt)))
  intro ev
  exact p.symmetric ((m.2.2 tu be).mpr (p.symmetric (rs_swap_contact p anc ta at' ev)))

#print axioms rs_swap_contact
#print axioms rs_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

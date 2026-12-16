import ReturnNextCubicTwist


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


/-- Without advancing the readings, the pole still forces the
    global direction laws. Failure of full growth then requires
    non-refutability of a conjugate pair of nontrivial cubic units. -/
theorem nx_cubic_plain (r : ReturnsAt K e f o)
    (plain : ∀ x d, K x e d → K e x d → ∃ a s t u,
      K a e s ∧ K e a t ∧ K s t u ∧ K d e u) :
    (∃ D, ordered_products r.spine D) ∧
    (¬ cl_full K → ¬ ¬ ∃ z t, z≠e ∧ Cube (Links K) e z e ∧
      Adjoint (Links K) e f z t ∧ Times (Links K) e f z t e ∧ z≠t) := by
  constructor
  · obtain ⟨x,d,xe,ex,de,_⟩ := pp_pole r
    obtain ⟨a,s,t,u,ae,ea,st,du⟩ := plain x d xe ex
    have edge : Cycle.OrthogonalOutputs K s t :=
      ⟨⟨a,e,ae,ea⟩,(compact_link r).mp ((datum_functional r.datum _ _ _ _ du de) ▸ st)⟩
    obtain ⟨_,_,_,_,law,_⟩ := sy_chosen r edge
    exact ⟨_,law⟩
  intro gap no
  apply gap
  apply (nx_cubic_repeat_iff r).mp
  intro b d M N be eb m ed
  have p := r.spine
  obtain ⟨a,x,y,u,ae,ea,xy,de⟩ := plain b d be eb
  have adj := Cycle.flip r ea ae
  obtain ⟨c,xx⟩ := p.product adj.1 adj.1
  have rd := lg_radial r.2 be
  have pair := line_pair p adj.1 adj xx
  have op := Seed.moves p.incidence p.moves
  obtain ⟨h,ch⟩ := op.solve p.origin (product_axis xx) rd
  have eq : c=d := by
    rcases p.split ((p.incidence.projective_plus p.moves _ _ _).mpr ch).2.1 with z|nz
    · exact op.single p.origin (op.plus_zero (product_axis xx) z) ch
    have bad : c≠d := by
      intro hd
      subst d
      exact nz ((op.cancel p.origin (op.plus_zero (product_axis xx) p.origin) ch) ▸ p.origin)
    obtain ⟨_,_,z,t,_,_,_,rest⟩ := nx_cubic_twist r xy de pair rd (product_axis xx) bad
    exact (no ⟨z,t,rest⟩).elim
  subst c
  obtain ⟨z,xz⟩ := m.1.1 x
  obtain ⟨k,dk⟩ := m.1.1 d
  obtain ⟨v,zy⟩ := Escape.table_value r z y
  have motion := sc_pair_of (show Equivalent (Links K) (Links K) from fun _ _ => Iff.rfl) m
  have dx := sc_product p motion ed adj.1 xz
  have dd := sc_product p motion ed rd dk
  have zx := p.associate dx xx dd
  exact ⟨a,x,y,u,z,k,v,ae,ea,xy,de,xz,dk,zy,Range.copy_entry r zy
    (line_pair p (product_axis dx) adj zx) (p.unit_pair (product_axis dd))⟩

#print axioms nx_cubic_plain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

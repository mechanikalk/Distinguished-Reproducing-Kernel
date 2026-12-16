import FibreReversal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- Reversal preserves and reflects every whole diagonal fibre. This
    part does not need a reconstruction hypothesis. -/
theorem fibre_invariant (c : Crosses K D) (xy : D x y) :
    K x x d ↔ K y y d := c.2.2 xy xy d

/-- A single match calibrates a nonzero opposite pair. Conversely
    any phase gives a match on the specified fibre, at its actual
    output, including when that output is far from the unit. -/
theorem single_iff (r : ReturnsAt K e f o) (ki : K i i d)
    (anti : ∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z)
    (ne : ¬ SameRow (Links K) i j)
    (central : ∃ H, CentralMotion K H ∧ SquaresTo K H Eq ∧ H i j) :
    (∃ b, K b b d ∧ ∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ↔
    ∃ u v, Cycle.OrthogonalOutputs K u v := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  obtain ⟨ij,s,ni⟩ := (sign_iff r).mp ⟨anti,ne,central⟩
  obtain ⟨w,prod⟩ := p.product ij.radial ij.1
  apply ((diagonal_iff r ki (line_pair p ij.radial ij prod)).trans
    (RankTest.normalizable p ab ij s ni prod).symm).trans
  constructor
  · rintro ⟨u,v,phase⟩
    exact ⟨u,v,(Cycle.output_iff r).mpr phase⟩
  rintro ⟨u,v,orth⟩
  exact ⟨u,v,(Cycle.output_iff r).mp orth⟩

/-- No distinguished point appears in this comparison of two return
    behaviours. One fixed representative and one reversed to its
    opposite have a common diagonal output. -/
theorem match_iff (r : ReturnsAt K e f o) :
    (∃ i j b d, K i i d ∧ K b b d ∧
      (∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z) ∧
      (∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ∧
      ¬ SameRow (Links K) i j ∧
      ∃ H, CentralMotion K H ∧ SquaresTo K H Eq ∧ H i j) ↔
    ∃ u v, Cycle.OrthogonalOutputs K u v := by
  constructor
  · rintro ⟨i,j,b,d,ki,kb,anti,fixed,ne,h⟩
    exact (single_iff r ki anti ne h).mp ⟨b,kb,fixed⟩
  rintro ⟨i,j,test⟩
  have p := r.spine
  obtain ⟨ij,prod,s⟩ := (Cycle.output_iff r).mp test
  have ni : ¬ Origin (Links K) i := by
    intro z
    obtain rfl := p.pin z
    exact (Cycle.orientations r test).1 (adjoint_unique p (adjoint_zero p) ij)
  obtain ⟨anti,ne,h⟩ := (sign_iff r).mpr ⟨ij,s,ni⟩
  obtain ⟨d,_,ki,_⟩ := Release.rises r i
  have ee := line_pair p (.inl rfl) (adjoint_unit p) (p.unit_right (.inl rfl))
  exact ⟨i,j,e,d,ki,Range.copy_entry r ki (line_pair p ij.radial ij prod) ee,
    anti,(reversal_iff r).mpr (adjoint_unit p),ne,h⟩

/-- There is no intermediate case in which some opposite pairs
    have fixed representatives of the same radius and others do not. -/
theorem all_or_none (r : ReturnsAt K e f o) (ki : K i i d) (kx : K x x t)
    (anti : ∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z)
    (ne : ¬ SameRow (Links K) i j)
    (c : ∃ H, CentralMotion K H ∧ SquaresTo K H Eq ∧ H i j)
    (rev : ∀ D, Corresponds D K K → Crosses K D → ∀ z, D x z → y=z)
    (diff : ¬ SameRow (Links K) x y)
    (h : ∃ H, CentralMotion K H ∧ SquaresTo K H Eq ∧ H x y) :
    (∃ b, K b b d ∧ ∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ↔
    ∃ b, K b b t ∧ ∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z :=
  (single_iff r ki anti ne c).trans (single_iff r kx rev diff h).symm

/-- The universal version on *all* diagonal fibres has a distinct
    meaning. It recovers the entire fixed norm-root property. -/
theorem all_iff (r : ReturnsAt K e f o) :
    (∀ x d, K x x d → ∃ b, K b b d ∧
      ∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ↔ FixedRoots (Links K) e f := by
  obtain ⟨p,anc,_⟩ := Release.geometry r
  constructor
  · rintro lift w ⟨i,j,ad,prod⟩
    obtain ⟨d,_,k,_⟩ := Release.rises r i
    exact (diagonal_iff r k (line_pair p ad.radial ad prod)).mp (lift i d k)
  intro roots x d kd
  obtain ⟨w,_,xx,_⟩ := pair_value p x x
  exact (diagonal_iff r kd xx).mpr (roots w (diagonal_square p anc xx))

#print axioms fibre_invariant
#print axioms single_iff
#print axioms match_iff
#print axioms all_or_none
#print axioms all_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre

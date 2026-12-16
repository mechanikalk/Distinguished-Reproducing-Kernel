import OrderedBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw PolarCode
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

variable {A B : polar_code_carrier (Links K) e}

/-- Reading the two code equations at a label and its negative
    gives exactly the pair of orthogonal outputs of the original table. -/
theorem ordered_phase_read (r : ReturnsAt K e f o)
    (ax : A.val x) (ny : (polar_code_neg r.spine A).val y) :
    ordered_phase r.spine A ↔ Cycle.OrthogonalOutputs K x y := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  have ra := polar_code_radial ax
  have ry := polar_code_radial ny
  have sign := (polar_code_neg_read p ax).mp ny
  have E := polar_code_one_read (Links K) e
  refine Iff.trans ?_ (Cycle.output_iff r).symm
  constructor
  · rintro ⟨sk,z,sq,ne⟩
    have adj := (polar_code_star_read p ax).mp ((polar_code_ext.mp sk y).mpr ny)
    obtain ⟨_,m⟩ := p.product ra ry
    have s := p.left_dist sign ((polar_code_mul_read p ax ax).mp sq) m (p.times_zero_right ra)
    have ei := op.cancel p.origin s (op.commute p.origin ((polar_code_neg_read p E).mp ne))
    exact ⟨adj,ei ▸ m,sign⟩
  rintro ⟨adj,xy,_⟩
  obtain ⟨z,sq⟩ := p.product ra ra
  have n := op.commute p.origin (p.left_dist sign sq xy (p.times_zero_right ra))
  exact ⟨⟨y,(polar_code_star_read p ax).mpr adj,ny⟩,
    z,(polar_code_mul_read p ax ax).mpr sq,(polar_code_neg_read p E).mpr n⟩

theorem ordered_phase_iff (r : ReturnsAt K e f o) :
    CentreRoots K ↔ ∃ a, ordered_phase r.spine a := by
  refine (Cycle.roots r).symm.trans ?_
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨j,_,neg⟩ := (Cycle.output_iff r).mp h
    have here : (polar_code_of x j.radial).val x := rfl
    exact ⟨_,(ordered_phase_read r here ((polar_code_neg_read r.spine here).mpr neg)).mpr h⟩
  rintro ⟨A,ph⟩
  obtain ⟨_,_,ax,_⟩ := A.property
  obtain ⟨_,_,ny,_⟩ := (polar_code_neg r.spine A).property
  exact ⟨_,_,(ordered_phase_read r ax ny).mp ph⟩

/-- Every phase fixes both possible orientations. The second is
    attained, and no single code can represent both. -/
theorem ordered_phase_orientations (r : ReturnsAt K e f o) (ph : ordered_phase r.spine A) :
    ¬ polar_code_eq A (polar_code_neg r.spine A) ∧
      ∀ B, ordered_phase r.spine B ↔
        polar_code_eq B A ∨ polar_code_eq B (polar_code_neg r.spine A) := by
  have p := r.spine
  obtain ⟨x,_,ax,_⟩ := A.property
  obtain ⟨y,_,ny,_⟩ := (polar_code_neg p A).property
  obtain ⟨diff,two⟩ := Cycle.orientations r ((ordered_phase_read r ax ny).mp ph)
  refine ⟨fun eq => diff ((polar_code_iff ax ny).mp eq),?_⟩
  intro B
  obtain ⟨u,_,bu,_⟩ := B.property
  obtain ⟨v,_,nv,_⟩ := (polar_code_neg p B).property
  refine Iff.trans ?_ ((two u).trans
    (or_congr (polar_code_iff bu ax).symm (polar_code_iff bu ny).symm))
  constructor
  · exact fun h => ⟨_,(ordered_phase_read r bu nv).mp h⟩
  rintro ⟨w,test⟩
  have sign := ((Cycle.output_iff r).mp test).2.2
  exact (ordered_phase_read r bu ((polar_code_neg_read p bu).mpr sign)).mpr test

theorem ordered_phase_neg (r : ReturnsAt K e f o) (ph : ordered_phase r.spine A) :
    ordered_phase r.spine (polar_code_neg r.spine A) :=
  ((ordered_phase_orientations r ph).2 _).mpr
    (.inr ((polar_code_equivalence (Links K) e).refl _))

theorem ordered_phase_nonzero (r : ReturnsAt K e f o) (ph : ordered_phase r.spine A) :
    ¬ polar_code_eq A (polar_code_zero r.spine) := by
  intro zero
  have p := r.spine
  have az := (polar_code_ext.mp zero o).mpr (polar_code_zero_read p)
  exact (ordered_phase_orientations r ph).1 ⟨_,az,(polar_code_neg_read p az).mpr
    ((Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin)⟩

#print axioms ordered_phase_read
#print axioms ordered_phase_iff
#print axioms ordered_phase_orientations
#print axioms ordered_phase_neg
#print axioms ordered_phase_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered

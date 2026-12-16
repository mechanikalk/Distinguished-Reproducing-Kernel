import ScriptCriterion

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell
open PencilMoves (product_axis)

/-- In a relational table the diagonal comparison reads the square of
    a fixed label. The two cells can share a value without any decoder. -/
theorem diagonal_read (law : ReturnsAt K e f o) {d t s : X}
    (sd : SquareValue (Links K) e f d) (ft : Adjoint (Links K) e f t t)
    (kt : K t t s) (kd : K d e s) : Times (Links K) e f t t d := by
  have p := law.spine
  obtain ⟨r,_,rs,mul⟩ := sd
  have rr := line_pair p rs.radial rs mul
  have kr := Range.copy_entry law kd (p.unit_pair (product_axis mul)) rr
  obtain ⟨u,sq⟩ := p.product ft.1 ft.1
  have tt := line_pair p ft.1 ft sq
  have le := norm_refl p (Range.paired_output law kd)
  have ud := norm_antisymm p ((Range.diagonal_order law tt rr kt kr).mp le)
    ((Range.diagonal_order law rr tt kr kt).mp le)
  exact ud ▸ sq

theorem column_iff (law : ReturnsAt K e f o) :
    (∀ x d, K x x d → ∃ u t s, K u e t ∧ K e u t ∧ K t t s ∧ K d e s) ↔
      FixedRoots (Links K) e f := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  constructor
  · intro col
    apply roots_of_shift p ab
    intro w a sw add
    have fa := norm_square_fixed p (square_sum p anc (unit_square p) sw add)
    have na := norm_sum_live p (unit_square p) sw p.unit add
    obtain ⟨x,_,adj,mul⟩ := sw
    have xx := line_pair p adj.radial adj mul
    obtain ⟨d,_,k,_⟩ := Release.rises law x
    have ca := Range.returned_form law k
      (show Projective.form (Links K) e true x x a from
        ⟨w,xx,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩)
    obtain ⟨u,t,s,ut,tu,tt,de⟩ := col x d k
    have ft := Cycle.flip law ut tu
    exact root_of_cube p ab fa na ca ft
      (diagonal_read law (Temperature.diagonal law k).1 ft tt de)
  intro roots x d k
  obtain ⟨a,⟨w,xx,sum⟩,ca⟩ := (ag x x d).mp k
  have add := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have sa := square_sum p anc (unit_square p) (diagonal_square p anc xx) add
  obtain ⟨_,fb,bb⟩ := roots a sa
  obtain ⟨u,add'⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) fb.1
  obtain ⟨t,_,te,_⟩ := Polar.dual_value p anc ab true u e
  have kt := (ag u e t).mpr te
  have ct := Range.returned_form law kt (p.unit_form add')
  have ft := RootCell.cube_fixed p ab fb ct
  have tt := cube_product p ab bb ct ct ca
  obtain ⟨s,_,ds,_⟩ := Polar.dual_value p anc ab true d e
  have ks := (ag d e s).mpr ds
  exact ⟨u,t,s,kt,(ag e u t).mpr (reverse_compact p te ft),
    Range.copy_entry law ks (p.unit_pair (Range.paired_output law k)) (line_pair p ft.1 ft tt),ks⟩

/-- The same unit column supplies symmetric squares and both skew
    orientations. Their mutual comparison returns the origin. -/
theorem unit_column (p : Repeat.Law K e f o) :
    (∀ x d, K x x d → ∃ u t s, K u e t ∧ K e u t ∧ K t t s ∧ K d e s) ∧
    ∃ z i j, K z e i ∧ K e z j ∧ K i j o ∧ i ≠ j ∧
      Adjoint (Links K) e f i j ∧ Times (Links K) e f i j e ∧ Plus (Links K) e f i j o := by
  obtain ⟨law,h,_⟩ := (Repeat.criterion K).mp p
  obtain ⟨i,j,test⟩ := (Cycle.roots law).mpr (Repeat.roots law h)
  have polar := (Cycle.output_iff law).mp test
  obtain ⟨z,zi,zj,ij⟩ := (Cycle.loop_iff law).mpr polar
  exact ⟨(column_iff law).mpr (script_roots p),z,i,j,zi,zj,ij,(Cycle.orientations law test).1,polar⟩

#print axioms diagonal_read
#print axioms column_iff
#print axioms unit_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit

import RaySigned

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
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

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- On any prescribed nonconstant diagonal, one old comparison
    remaining unchanged for two turns detects the central rotation. -/
theorem old_entry (r : ReturnsAt K e f o) (ww : K w w d) (ne : d ≠ e) :
    (let Q := Links K
     ∃ x z y u a, K x x d ∧ Cycle.Exchange Q e f x z ∧
       Cycle.Plane Q e f o x y ∧ Cycle.Plane Q e f o y u ∧
       K x z a ∧ K y z a ∧ K u z a) ↔ CentreRoots K := by
  constructor
  · rintro ⟨x,z,y,u,a,xx,s,t,t',old,k,l⟩
    have nx : ¬ Origin (Links K) x := fun ox => ne ((Temperature.ball_compact_unit r xx).mpr ox)
    have eq := retain_half r s ((plane_square r.spine x u).mp ⟨_,t,t'⟩) old l
    exact (cell_selection r).mp ⟨x,y,z,nx,s,t,eq ▸ old,eq ▸ k⟩
  intro roots
  obtain ⟨x,y,z,xx,s,t,old,k⟩ := joint_radius r roots ww
  have nx : ¬ Origin (Links K) x := fun ox => ne ((Temperature.ball_compact_unit r xx).mpr ox)
  obtain ⟨u,t'⟩ := plane_total r.spine y
  obtain ⟨a,one,two,three⟩ := (retain_two r nx s t t').mpr
    ((disjoint_iff_spread r nx t).mp ((two_cells r nx s t).mp ⟨old,k⟩))
  exact ⟨x,z,y,u,a,xx,s,t,t',one,two,three⟩

/-- For a given point there is an unchanged exchange entry through
    two successive turns exactly on one of the two lines. -/
theorem two_lines (r : ReturnsAt K e f o) (h : OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v)
    (nx : ¬ Origin (Links K) x) :
    let Q := Links K
    (∃ z y w a, Cycle.Exchange Q e f x z ∧ Cycle.Plane Q e f o x y ∧
        Cycle.Plane Q e f o y w ∧ K x z a ∧ K y z a ∧ K w z a) ↔
      (∃ b, ProjectiveScale Q e b u x) ∨ (∃ c, ProjectiveScale Q e c v x) := by
  intro Q
  constructor
  · rintro ⟨z,y,w,a,s,t,t',old,k,l⟩
    have gap := (disjoint_iff_spread r nx t).mpr
      ((retain_two r nx s t t').mp ⟨a,old,k,l⟩)
    obtain ⟨b,sc⟩ := (gap_iff r nx t).mp gap
    rcases ((Cycle.orientations r h).2 b).mp (scalar_of_ray r nx t sc) with hi|hj
    · exact .inl ((ray_line r h gu x).mp ⟨y,t,hi ▸ sc⟩)
    exact .inr ((ray_line r (reversed r h) gv x).mp ⟨y,t,hj ▸ sc⟩)
  intro onLine
  have image : ∃ y, Cycle.Plane Q e f o x y ∧ ∃ b, ProjectiveScale Q e b x y := by
    rcases onLine with hx|hx
    · obtain ⟨y,t,sc⟩ := (ray_line r h gu x).mpr hx
      exact ⟨y,t,_,sc⟩
    obtain ⟨y,t,sc⟩ := (ray_line r (reversed r h) gv x).mpr hx
    exact ⟨y,t,_,sc⟩
  obtain ⟨y,t,sc⟩ := image
  obtain ⟨z,s⟩ := exchange_total r.spine x
  obtain ⟨w,t'⟩ := plane_total r.spine y
  obtain ⟨a,k,l,m⟩ := (retain_two r nx s t t').mpr
    ((disjoint_iff_spread r nx t).mp ((gap_iff r nx t).mpr sc))
  exact ⟨z,y,w,a,s,t,t',k,l,m⟩

theorem lines_disjoint (r : ReturnsAt K e f o) (h : OrthogonalOutputs K i j)
    (gu : Grid (Links K) e f e j u) (gv : Grid (Links K) e f e i v)
    (sx : ProjectiveScale (Links K) e a u x) (tx : ProjectiveScale (Links K) e b v x) :
    Origin (Links K) x :=
  diagonal_null r.spine (ray_orthogonal r h gu gv sx tx)

/-- The displacement in one step is read by the side quadrance.
    Retaining the old entry does not identify the two points. -/
theorem motion_measure (r : ReturnsAt K e f o)
    (t : Cycle.Plane (Links K) e f o x y) (nx : ¬ Origin (Links K) x) :
    let Q := Links K
    ∃ a b, Projective.pairing Q e x x a ∧ Plus Q e f a a b ∧ SideQuadrance Q e x y b ∧
      ¬ Origin Q b ∧ ¬ SameRow Q x y := by
  intro Q
  have p := r.spine
  obtain ⟨a,_,xx,_⟩ := pair_value p x x
  obtain ⟨b,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin xx.1 xx.1
  have side := turn_quadrance r t xx add
  have diff := plane_separates p nx t
  exact ⟨a,b,xx,add,side,fun zero => diff ((side_zero p side).mp zero),diff⟩

#print axioms old_entry
#print axioms two_lines
#print axioms lines_disjoint
#print axioms motion_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle

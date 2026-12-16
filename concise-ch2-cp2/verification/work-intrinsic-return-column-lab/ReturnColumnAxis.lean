import ReturnColumnCodes
import ReturnRowAcross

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

/-- One code cannot describe two different rows. A row may have any
number of codes unless it lies on the distinguished line. -/
def col_axis (Q : X → X → Prop) (e : X) :=
  ∃ (Y : Type) (G : X → Y → Prop), (∀ x, ∃ p, G x p) ∧
    (∀ {x y p}, G x p → G y p → SameRow Q x y) ∧
    ∀ {x y p q}, G x p → G y q → Aligned Q e x → SameRow Q x y → p=q

theorem col_axis_of_model (m : col_model Q) : col_axis Q e := by
  obtain ⟨Y,G,tot,read⟩ := (col_model_iff.mp m).2
  exact ⟨Y,G,tot,fun xp yp => (read xp yp).mpr rfl,
    fun xp yq _ r => (read xp yq).mp r⟩

theorem col_axis_of_cover {A : X → Prop}
    (cover : ∀ x, ∃ y, SameRow Q x y ∧ A y)
    (dist : ∀ {x y}, A x → A y → Aligned Q e x → SameRow Q x y → x=y) :
    col_axis Q e := by
  refine ⟨Subtype A,fun x p => SameRow Q x p.val,?_,?_,?_⟩
  · intro x
    obtain ⟨y,r,h⟩ := cover x
    exact ⟨⟨y,h⟩,r⟩
  · exact fun {x y p} xp yp t => (xp t).trans (yp t).symm
  rintro x y p q xp yq ⟨a,ra,ax⟩ row
  exact Subtype.ext (dist p.property q.property
    ⟨a,ra,fun t => (ax t).trans (xp t)⟩
    (fun t => (xp t).symm.trans ((row t).trans (yq t))))

/-- No choice of an element in each class and no test for membership in
the axis is needed.  Retain every inhabited code. -/
theorem col_axis_bridge (sy : ∀ x y, Q x y → Q y x) (c : col_axis Q e) :
    ∃ (Z : Type) (R : Z → Z → Prop) (L : X → Z → Prop) (E : Z),
      Bridge Q R L ∧ L e E ∧ DistinctAxis R E := by
  obtain ⟨Y,G,tot,read,ax⟩ := c
  let Z := Subtype (fun p : Y => ∃ x, G x p)
  let L := fun (x : X) (p : Z) => G x p.val
  let R := fun (p q : Z) => ∃ x y, L x p ∧ L y q ∧ Q x y
  have d : Bridge Q R L := by
    refine ⟨?_,fun p => p.property,?_⟩
    · intro x
      obtain ⟨p,xp⟩ := tot x
      exact ⟨⟨p,x,xp⟩,xp⟩
    intro x y p q xp yq
    refine ⟨fun xy => ⟨x,y,xp,yq,xy⟩,?_⟩
    rintro ⟨a,b,ap,bq,ab⟩
    exact (col_sym sy (read bq yq) x).mp ((read ap xp b).mp ab)
  obtain ⟨E,de⟩ := d.left e
  refine ⟨Z,R,L,E,d,de,?_⟩
  intro p q r row
  obtain ⟨x,xp⟩ := d.right p
  obtain ⟨y,yq⟩ := d.right q
  have a := (ir_aligned d de xp).mpr (rw_align r)
  have h := (ir_push_row d xp yq).mpr (fun t => (row t).symm)
  exact (Subtype.ext (ax xp yq a h) : p=q).symm

/-- In the presence of the row conditions, coding the axis suffices to
code every row. This is the geometric step. -/
theorem col_axis_iff (w : rw_at Q e) : col_model Q ↔ col_axis Q e := by
  refine ⟨col_axis_of_model,?_⟩
  intro c
  have sy : ∀ x y, Q x y → Q y x := by
    obtain ⟨_,_,_,_,_,h⟩ := w
    exact h.1
  obtain ⟨Z,R,L,E,d,de,dist⟩ := col_axis_bridge sy c
  obtain ⟨K,L',sol⟩ := rw_pointed.mpr ⟨rw_transfer d de w,dist⟩
  exact (col_bridge d).mpr (col_phase (op_solution.mpr ⟨E,K,L',sol⟩))

/-- The precise criterion for a solution on some presentation of a
pointed relation. No name in the given relation is assumed unique. -/
theorem col_solution_iff :
    (∃ (Z : Type) (R : Z → Z → Prop) (L : X → Z → Prop) (E : Z),
      Bridge Q R L ∧ L e E ∧ ∃ K H, rf_solution R E K H) ↔ rw_at Q e ∧ col_axis Q e := by
  constructor
  · rintro ⟨Z,R,L,E,d,de,K,H,sol⟩
    have w := (rw_invariant d de).mpr (rw_pointed.mp ⟨K,H,sol⟩).1
    exact ⟨w,col_axis_of_model ((col_bridge d).mpr
      (col_phase (op_solution.mpr ⟨E,K,H,sol⟩)))⟩
  rintro ⟨w,c⟩
  obtain ⟨Z,R,L,d,sep⟩ := (col_axis_iff w).mpr c
  obtain ⟨E,de⟩ := d.left e
  exact ⟨Z,R,L,E,d,de,rw_pointed.mpr
    ⟨rw_transfer d de w,fun {_ _} _ row => sep _ _ row⟩⟩

#print axioms col_axis
#print axioms col_axis_of_model
#print axioms col_axis_of_cover
#print axioms col_axis_bridge
#print axioms col_axis_iff
#print axioms col_solution_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnRowSolution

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- A row may have arbitrarily many labels outside the axis.
    Sharing a label anywhere implies equality of readings. -/
def rw_axis_codes (Q : X → X → Prop) (e : X) :=
  ∃ (Y : Type) (G : X → Y → Prop), (∀ x, ∃ p, G x p) ∧
    (∀ {x y p}, G x p → G y p → SameRow Q x y) ∧
    ∀ {x y p q}, G x p → G y q → Aligned Q e x → SameRow Q x y → p=q

theorem rw_axis_codes_of_cover {A : X → Prop}
    (cover : ∀ x, ∃ y, SameRow Q x y ∧ A y)
    (dist : ∀ {x y}, A x → A y → Aligned Q e x → SameRow Q x y → x=y) :
    rw_axis_codes Q e := by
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
theorem rw_axis_codes_bridge (sy : ∀ x y, Q x y → Q y x) (c : rw_axis_codes Q e) :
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
    exact sy _ _ ((read bq yq x).mp (sy _ _ ((read ap xp b).mp ab)))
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
theorem rw_axis_iff (w : rw_at Q e) : rw_indexed Q ↔ rw_axis_codes Q e := by
  constructor
  · rintro ⟨Y,G,tot,read⟩
    exact ⟨Y,G,tot,fun xp yp => (read _ _ _ _ xp yp).mpr rfl,
      fun xp yq _ r => (read _ _ _ _ xp yq).mp r⟩
  intro c
  obtain ⟨Z,R,L,E,d,de,dist⟩ := rw_axis_codes_bridge (rw_sym w) c
  obtain ⟨K,H,sol⟩ := rw_pointed.mpr ⟨rw_transfer d de w,dist⟩
  exact rw_indices d (rw_read (rw_split.mp sol).2).2

theorem rw_local_answer :
    (∃ K L, rw_solution Q e K L) ↔ rw_at Q e ∧ rw_axis_codes Q e :=
  rw_answer.trans ⟨fun ⟨w,r⟩ => ⟨w,(rw_axis_iff w).mp r⟩,
    fun ⟨w,r⟩ => ⟨w,(rw_axis_iff w).mpr r⟩⟩

theorem rw_present :
    (∃ K L, rw_solution Q e K L) ↔
    ∃ (Z : Type) (R : Z → Z → Prop) (G : X → Z → Prop) (E : Z),
      Bridge Q R G ∧ G e E ∧ ∃ K L, rf_solution R E K L := by
  constructor
  · intro s
    obtain ⟨h,c⟩ := rw_local_answer.mp s
    obtain ⟨Z,R,G,E,d,de,dist⟩ := rw_axis_codes_bridge (rw_sym h) c
    exact ⟨Z,R,G,E,d,de,rw_pointed.mpr ⟨rw_transfer d de h,dist⟩⟩
  rintro ⟨Z,R,G,E,d,de,K,L,r⟩
  exact (rw_bridge_iff d de).mpr ⟨K,L,(rw_split.mp r).2⟩

#print axioms rw_axis_codes
#print axioms rw_axis_codes_of_cover
#print axioms rw_axis_codes_bridge
#print axioms rw_axis_iff
#print axioms rw_local_answer
#print axioms rw_present
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

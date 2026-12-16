import ReturnComplexFaceTable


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}

/-- Both inputs use the genuine open ball recovered from the compact
    incidence. Reversing either one stays in that ball. The inverse
    in both displayed directions never takes the zero branch. -/
theorem cs_face_ball (h : rf_solution Q e K L) (ix : UnitInterior (Links K) x)
    (iy : UnitInterior (Links K) y) :
    ∃ b, cs_face_neg (Links K) y b ∧ UnitInterior (Links K) b ∧
      (∀ z, L x y z ↔ ∃ a, K x b a ∧ Projective.inverse (Links K) e a z) ∧
      (∀ z, K x b z ↔ ∃ a, L x y a ∧ Projective.inverse (Links K) e a z) := by
  have hk := (rf_again h).1
  obtain ⟨d,s,t⟩ := cs_face_action (po_sound (ev_solution_iff.mp (rf_solution_iff.mp hk))).1
  obtain ⟨b,yb⟩ := d.left y
  have live {a} (cell : L x y a) : ¬ Origin (Links K) a :=
    bs_solution_no_pole h ⟨x,y,ix,iy,cell⟩
  refine ⟨b,yb,(t _ _ yb).mp iy,?_,?_⟩
  · intro z
    have link := (cs_face_column hk yb x z).1
    constructor
    · intro l
      obtain ⟨a,k,r⟩ := link.mp l
      exact ⟨a,k,r.resolve_left (fun p => live l p.2)⟩
    exact fun ⟨a,k,r⟩ => link.mpr ⟨a,k,.inr r⟩
  intro z
  have link := (cs_face_column hk (s _ _ yb) x z).2
  constructor
  · intro k
    obtain ⟨a,l,r⟩ := link.mp k
    exact ⟨a,l,r.resolve_left (fun p => live l p.1)⟩
  exact fun ⟨a,l,r⟩ => link.mpr ⟨a,l,.inr r⟩

/-- Strictly interior compact readings, too, avoid zero. -/
theorem cs_face_live (h : rf_solution Q e K L) (v : bs_open (Links K) K z) :
    ¬ Origin (Links K) z := by
  obtain ⟨x,y,ix,iy,k⟩ := v
  have hk := (rf_again h).1
  obtain ⟨d,_,t⟩ := cs_face_action (po_sound (ev_solution_iff.mp (rf_solution_iff.mp hk))).1
  obtain ⟨b,yb⟩ := d.left y
  intro zero
  have l := (cs_face_column hk yb x z).2.mp k
  obtain ⟨a,la,flip⟩ := l
  have az : FlipLabel (Links K) e z z := .inl ⟨zero,zero⟩
  have eq := (cs_face_inverse hk az).2 a flip
  exact bs_solution_no_pole h ⟨x,b,ix,(t _ _ yb).mp iy,eq ▸ la⟩ zero

/-- Restricting both tables to the same ball, their ranges are
    exactly reciprocal images of one another. -/
theorem cs_face_range (h : rf_solution Q e K L) (z : X) :
    (bs_open (Links K) L z ↔ ∃ a, bs_open (Links K) K a ∧ Projective.inverse (Links K) e a z) ∧
    (bs_open (Links K) K z ↔ ∃ a, bs_open (Links K) L a ∧ Projective.inverse (Links K) e a z) := by
  have hk := (rf_again h).1
  obtain ⟨d,s,t⟩ := cs_face_action (po_sound (ev_solution_iff.mp (rf_solution_iff.mp hk))).1
  constructor
  · constructor
    · rintro ⟨x,y,ix,iy,l⟩
      obtain ⟨b,_,ib,left,_⟩ := cs_face_ball h ix iy
      obtain ⟨a,k,r⟩ := (left z).mp l
      exact ⟨a,⟨x,b,ix,ib,k⟩,r⟩
    rintro ⟨a,⟨x,b,ix,ib,k⟩,r⟩
    obtain ⟨y,by'⟩ := d.left b
    exact ⟨x,y,ix,(t _ _ by').mp ib,(cs_face_column hk (s _ _ by') x z).1.mpr ⟨a,k,.inr r⟩⟩
  constructor
  · rintro ⟨x,y,ix,iy,k⟩
    obtain ⟨b,yb⟩ := d.left y
    obtain ⟨a,l,r⟩ := (cs_face_column hk yb x z).2.mp k
    have val : bs_open (Links K) L a := ⟨x,b,ix,(t _ _ yb).mp iy,l⟩
    exact ⟨a,val,r.resolve_left (fun p => bs_solution_no_pole h val p.1)⟩
  rintro ⟨a,⟨x,y,ix,iy,l⟩,r⟩
  obtain ⟨b,_,ib,_,right⟩ := cs_face_ball h ix iy
  exact ⟨x,b,ix,ib,(right z).mpr ⟨a,l,r⟩⟩

#print axioms cs_face_ball
#print axioms cs_face_live
#print axioms cs_face_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnPureRecordRows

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

theorem pure_record_total (s : Start Q e f o) (a : rf_exact Q A) (x y : X) :
    (∃ z, rf_value Q A e x y z) ∧ (∃ z, rf_partner Q A e x y z) := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p s.from_contact ab a
  constructor
  · have pull := pure_record_pull s a x y
    obtain ⟨z,_,v,_⟩ := ev_uniform p ab pull
    exact ⟨z,(rf_unit p s.from_contact ab pull).mpr v⟩
  obtain ⟨t,g,_⟩ := (sum_laws p).inverse x
  have pull := pure_record_pull s a t y
  obtain ⟨b,rb,v,_⟩ := ev_uniform p ab pull
  have undo : ∃ z, NativeIncidencePlane.Reciprocal Q e f b z := by
    rcases p.split rb with z|n
    · exact ⟨o,.inl ⟨z,p.origin⟩⟩
    obtain ⟨w,_,_,inv,_⟩ := p.two_sided_inverse rb n
    exact ⟨w,.inr inv⟩
  obtain ⟨z,m⟩ := undo
  exact ⟨z,t,(rf_cycle_iff p s.from_contact r).mpr g,
    (rf_inverse_iff p s.from_contact ab pull).mpr ((ev_undo_iff p ab pull v).mpr m)⟩

/-- The empty row returns the unit at every column, and a diagonal
    value is available at the unit for the radial order. -/
def pure_record_ready (K : X → X → X → Prop) (e : X) :=
  ∃ x, Origin (Links K) x ∧ (∀ y, K x y e) ∧ ∃ z, K e e z

theorem pure_record_carry {Y : Type} {G : X → Y → Prop} {E O : Y}
    {J : Y → Y → Y → Prop}
    (left : ∀ x, ∃ u, G x u) (right : ∀ u, ∃ x, G x u)
    (mark : G e E) (carry : ir_carry G K J)
    (zero : ∀ y z, (J O y z ↔ z=E) ∧ (J y O z ↔ z=E))
    (live : ∃ y, ¬ J E y E) (diag : ∃ z, J E E z) : pure_record_ready K e := by
  obtain ⟨x,xo⟩ := right O
  have bare {t u} (te : G t E) (row : ConstantRow K t u) : False := by
    obtain ⟨v,g⟩ := left u
    have eq := (zero E v).2.mp ((carry te xo g).mp (row x))
    obtain ⟨w,h⟩ := live
    obtain ⟨y,b⟩ := right w
    exact h (eq ▸ (carry te b g).mp (row y))
  refine ⟨x,?_,?_,?_⟩
  · intro y
    obtain ⟨w,yw⟩ := left y
    rintro (⟨t,_,m,row⟩|⟨t,_,m,row⟩)
    · obtain ⟨v,g⟩ := left t
      have eq := (zero w v).1.mp ((carry xo yw g).mp m)
      exact bare (eq ▸ g) row
    obtain ⟨v,g⟩ := left t
    have eq := (zero w v).2.mp ((carry yw xo g).mp m)
    exact bare (eq ▸ g) row
  · intro y
    obtain ⟨w,yw⟩ := left y
    exact (carry xo yw mark).mpr ((zero w E).1.mpr rfl)
  obtain ⟨v,ev⟩ := diag
  obtain ⟨z,zv⟩ := right v
  exact ⟨z,(carry mark mark zv).mpr ev⟩

theorem pure_record_tables (sol : rf_solution Q e K L) :
    pure_record_ready K e ∧ pure_record_ready L e := by
  obtain ⟨_,Y,R,G,E,O,C,b,d,h,a,u,v⟩ := sol
  obtain ⟨F,s⟩ := ev_forward (rf_forward h).1
  have left : ∀ x, ∃ y, G x y := b.elim (fun h => h.left) (fun h => h.left)
  have right : ∀ y, ∃ x, G x y := b.elim (fun h => h.right) (fun h => h.right)
  have z := s.1.spine.origin
  have live := pure_record_live s a
  have diag := pure_record_total s a E E
  exact ⟨pure_record_carry (O := O) left right d u (fun _ _ =>
    ⟨(pure_record_zero s a (.inl z)).1,(pure_record_zero s a (.inr z)).1⟩) live.1 diag.1,
    pure_record_carry (O := O) left right d v (fun _ _ =>
    ⟨(pure_record_zero s a (.inl z)).2,(pure_record_zero s a (.inr z)).2⟩) live.2 diag.2⟩

#print axioms pure_record_total
#print axioms pure_record_ready
#print axioms pure_record_carry
#print axioms pure_record_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

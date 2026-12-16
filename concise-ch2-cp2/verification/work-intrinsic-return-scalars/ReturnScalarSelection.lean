import ReturnScalarRealize
import ReturnScalarLine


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

variable {Z Z' : Type} {P : Z → Z → Prop} {P' : Z' → Z' → Prop}
variable {a₁ b₁ c₁ : Z} {a₂ b₂ c₂ : Z'} {C D' : Y → Y → Y → Prop}

/-- On a marked instance, the original plane itself may be used. -/
theorem cx_direct (h : rf_law Q e o) (s : Start Q e f o) :
    cx_frame (Dual Q e true) e Q e f o := by
  have v := (po_outputs (ev_solution_iff.mp (rf_solution_iff.mp (tn_direct h)))).1
  obtain ⟨_,_,r⟩ := rf_old.mp h
  have b := po_focus r (.inl (bridge_identity Q))
  exact ⟨h,s,Eq,⟨b.left,b.right,fun i j => (v _ _).symm.trans (b.edge i j)⟩,rfl⟩

/-- Any frames witnessing the two solutions give the same test.
    Compare addition and incidence only on the two fixed lines. -/
theorem cx_selection (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (u : cx_frame K e P a₁ b₁ c₁) (v : cx_frame C E P' a₂ b₂ c₂) :
    (∃ T, cx_line P a₁ b₁ P' a₂ b₂ T) ↔
      ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K C ∧ ir_carry G L D' := by
  refine ((cx_frames u v).trans (cx_line_iff u.2.1 v.2.1)).symm.trans ?_
  constructor
  · intro d
    obtain ⟨G,b,_,_,k,l⟩ := (tn_classification h j).1.mp d
    exact ⟨G,b.left,b.right,k,l⟩
  rintro ⟨G,m,n,k,_⟩
  exact ⟨G,tn_links m n k⟩

theorem cx_incidence (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (u : cx_frame K e P a₁ b₁ c₁) (v : cx_frame C E P' a₂ b₂ c₂) :
    (∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G) ↔
    ∃ T, cx_line P a₁ b₁ P' a₂ b₂ T :=
  (tn_remaining h j).trans (cx_selection h j u v).symm

/-- The universal orbit claim is equivalent to matching only the
    self-adjoint additive incidence lines of marked instances. -/
theorem cx_universal :
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e f o : X) (E F O : Y), rf_law Q e o → Start Q e f o →
      rf_law R E O → Start R E F O → ∃ T, cx_line Q e f R E F T) ↔
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (a : Y) K L C D, rf_solution Q e K L → rf_solution R a C D →
      ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K C ∧ ir_carry G L D) := by
  constructor
  · intro all _ _ _ _ _ _ _ _ _ _ h j
    obtain ⟨_,_,_,_,_,u⟩ := cx_source h
    obtain ⟨_,_,_,_,_,v⟩ := cx_source j
    exact (cx_selection h j u v).mp (all _ _ _ _ _ _ _ _ _ _ u.1 u.2.1 v.1 v.2.1)
  intro all X Y Q R e f o E F O a s b t
  exact (cx_selection (tn_direct a) (tn_direct b) (cx_direct a s) (cx_direct b t)).mpr
    (all X Y Q R e E _ _ _ _ (tn_direct a) (tn_direct b))

#print axioms cx_direct
#print axioms cx_selection
#print axioms cx_incidence
#print axioms cx_universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnComplexFaceBall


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

/-- The original solution sentence is equivalent to specifying one
    face and checking that the other is its recovered transform. -/
theorem cs_face_select :
    (rf_solution Q e K L ↔ pj_datum Q ∧ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree (cs_face_other K) L) ∧
    (rf_solution Q e K L ↔ pj_datum Q ∧ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree L (Dual Q e false) ∧ Agree (cs_face_other L) K) := by
  constructor
  · constructor
    · intro h
      have q := rf_exist.mpr ⟨e,K,L,h⟩
      obtain ⟨p,u,k,_⟩ := (rf_selection q).mp h
      exact ⟨q,p,u,k,(cs_face_independent h).1⟩
    rintro ⟨q,p,u,k,v⟩
    have h : rf_solution Q e K (Dual Q e false) :=
      (rf_selection q).mpr ⟨p,u,k,fun _ _ _ => Iff.rfl⟩
    exact cs_face_replace h (fun _ _ _ => Iff.rfl)
      (fun x y z => (v x y z).symm.trans ((cs_face_independent h).1 x y z))
  constructor
  · intro h
    have q := rf_exist.mpr ⟨e,K,L,h⟩
    obtain ⟨p,u,_,l⟩ := (rf_selection q).mp h
    exact ⟨q,p,u,l,(cs_face_independent h).2⟩
  rintro ⟨q,p,u,l,v⟩
  have h : rf_solution Q e (Dual Q e true) L :=
    (rf_selection q).mpr ⟨p,u,fun _ _ _ => Iff.rfl,l⟩
  exact cs_face_replace h
    (fun x y z => (v x y z).symm.trans ((cs_face_independent h).2 x y z))
    (fun _ _ _ => Iff.rfl)

/-- Either choice of face alone suffices in the existence question. -/
theorem cs_face_single :
    (pj_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)) ∧
    (pj_datum Q ↔ ∃ e L, rf_solution Q e (cs_face_other L) L) := by
  constructor
  · constructor
    · intro q
      obtain ⟨e,K,L,h⟩ := rf_exist.mp q
      exact ⟨e,K,cs_face_replace h (fun _ _ _ => Iff.rfl) (cs_face_independent h).1⟩
    exact fun ⟨e,K,h⟩ => rf_exist.mpr ⟨e,K,_,h⟩
  constructor
  · intro q
    obtain ⟨e,K,L,h⟩ := rf_exist.mp q
    exact ⟨e,L,cs_face_replace h (cs_face_independent h).2 (fun _ _ _ => Iff.rfl)⟩
  exact fun ⟨e,L,h⟩ => rf_exist.mpr ⟨e,_,L,h⟩

/-- One unsigned table tested on its own incidence, without a
    companion table, preselected orientation or supplied reference. -/
def cs_face_valid (K : X → X → X → Prop) :=
  pj_datum (Links K) ∧ ∃ e, DistinctAxis (Links K) e ∧ po_unit_row (Links K) e ∧
    (Agree K (Dual (Links K) e true) ∨ Agree K (Dual (Links K) e false))

theorem cs_face_valid_iff :
    cs_face_valid K ↔ ∃ Q e L, rf_solution Q e K L ∨ rf_solution Q e L K := by
  constructor
  · rintro ⟨q,e,p,u,k|l⟩
    · exact ⟨Links K,e,cs_face_other K,.inl (cs_face_select.1.mpr
        ⟨q,p,u,k,fun _ _ _ => Iff.rfl⟩)⟩
    exact ⟨Links K,e,cs_face_other K,.inr (cs_face_select.2.mpr
      ⟨q,p,u,l,fun _ _ _ => Iff.rfl⟩)⟩
  rintro ⟨Q,e,L,h|h⟩
  · obtain ⟨q,p,u,k,_⟩ := cs_face_select.1.mp (rf_again h).1
    exact ⟨q,e,p,u,.inl k⟩
  obtain ⟨q,p,u,l,_⟩ := cs_face_select.2.mp (rf_again h).2.1
  exact ⟨q,e,p,u,.inr l⟩

/-- The unmarked change of face acts freely with period two on these
    tables, up to entrywise agreement. A pole orients the result. -/
theorem cs_face_cycle (v : cs_face_valid K) :
    cs_face_valid (cs_face_other K) ∧ Agree (cs_face_other (cs_face_other K)) K ∧
    ¬ Agree (cs_face_other K) K ∧ (Pole K ↔ ¬ Pole (cs_face_other K)) ∧
    ∃ e, (rf_solution (Links K) e K (cs_face_other K) ∧ ¬ Pole K) ∨
      (rf_solution (Links K) e (cs_face_other K) K ∧ Pole K) := by
  obtain ⟨q,e,p,u,k|l⟩ := v
  · have h : rf_solution (Links K) e K (cs_face_other K) :=
      cs_face_select.1.mpr ⟨q,p,u,k,fun _ _ _ => Iff.rfl⟩
    obtain ⟨_,_,no,pole⟩ := cs_face_unit h
    have i := cs_face_involution h
    exact ⟨cs_face_valid_iff.mpr ⟨_,e,K,.inr h⟩,i.1,i.2.2.1,
      ⟨fun t => (no t).elim,fun t => (t pole).elim⟩,e,.inl ⟨h,no⟩⟩
  have h : rf_solution (Links K) e (cs_face_other K) K :=
    cs_face_select.2.mpr ⟨q,p,u,l,fun _ _ _ => Iff.rfl⟩
  obtain ⟨_,_,no,pole⟩ := cs_face_unit h
  have i := cs_face_involution h
  exact ⟨cs_face_valid_iff.mpr ⟨_,e,K,.inl h⟩,i.2.1,i.2.2.2,
    ⟨fun _ => no,fun _ => pole⟩,e,.inr ⟨h,pole⟩⟩

#print axioms cs_face_select
#print axioms cs_face_single
#print axioms cs_face_valid
#print axioms cs_face_valid_iff
#print axioms cs_face_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

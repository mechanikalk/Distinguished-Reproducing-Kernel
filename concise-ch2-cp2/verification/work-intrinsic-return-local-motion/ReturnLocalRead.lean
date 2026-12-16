import ReturnLocalDatum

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
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem lm_fixed_read (v : lm_test Q e o D) :
    ∃ M, gr_return (po_core Q) e o M := by
  obtain ⟨M,g⟩ := lm_growth.mp (lm_read.mp v).2.2
  exact ⟨M,po_move_return g (lm_core v).reverse⟩

theorem lm_fixed_back (u : lm_test Q a b D) (g : gr_return (po_core Q) e o M) :
    lm_test Q e o D :=
  lm_read.mpr ⟨u.1,u.2.1,lm_growth.mpr ⟨M,po_move_return g (lm_core u)⟩⟩

theorem lm_respond (v : lm_test Q e o D) :
    rf_solution Q e (Dual Q e true) (Dual Q e false) := by
  have t : lm_datum Q := ⟨_,_,_,v⟩
  obtain ⟨p,u⟩ := (po_units (lm_polar.mp t) e).mp ⟨o,lm_fixed_read v⟩
  exact (rf_selection (lm_exact.mp t)).mpr ⟨p,u,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem lm_readback (h : rf_solution Q e K L) :
    ∃ o D, lm_test Q e o D := by
  obtain ⟨u,o,M,g,_⟩ := po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨a,b,D,t⟩ := lm_polar.mpr u
  exact ⟨o,D,lm_fixed_back t g⟩

/-- Both the input test and the observed readings are characterized
    at the original reference. No change of unit is hidden here. -/
theorem lm_selection :
    rf_solution Q e K L ↔ (∃ o D, lm_test Q e o D) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  constructor
  · intro h
    exact ⟨lm_readback h,((rf_selection (rf_exist.mpr ⟨_,_,_,h⟩)).mp h).2.2⟩
  rintro ⟨⟨o,D,v⟩,k,l⟩
  exact cs_face_replace (lm_respond v) k l

theorem lm_output (v : lm_test Q e o D) (h : rf_solution Q a K L) :
    Equivalent (ProbeHit Q D) (Links K) ∧
    (∀ x, Origin Q x ↔ x=o) ∧
    (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) := by
  have p := ev_solution_iff.mp (rf_solution_iff.mp h)
  obtain ⟨M,m⟩ := lm_growth.mp (lm_read.mp v).2.2
  refine ⟨fun x y => (lm_core v x y).symm.trans ((po_outputs p).1 x y),
    ?_,po_total p,(rf_again h).2.2.2.2⟩
  intro x
  apply Iff.trans _ ((gr_origin m.1).2.1 x)
  constructor
  · exact fun z y ⟨u,_,xu⟩ => z u xu
  intro z t xt
  obtain ⟨y,yt⟩ := v.2.1.1.2.1 t
  exact z y ⟨t,yt,xt⟩

theorem lm_same_marks (u : lm_test Q e o D) (v : lm_test Q a b M) :
    o=b ∧ (∃ N, Bridge Q Q N ∧ N e a) ∧
    ∀ x y z, D x y → M x z → SameRow Q y z := by
  have q := (lm_polar (Q:=Q)).mp ⟨_,_,_,u⟩
  have w := (po_units q e).mp ⟨_,lm_fixed_read u⟩
  have t := (po_units q a).mp ⟨_,lm_fixed_read v⟩
  have r := lm_respond u
  exact ⟨((lm_output v r).2.1 o).mp (((lm_output u r).2.1 o).mpr rfl),
    ((po_orbit q).2 e a w.2).mp t.2,fun _ _ _ => lm_unique u v⟩

#print axioms lm_fixed_read
#print axioms lm_fixed_back
#print axioms lm_respond
#print axioms lm_readback
#print axioms lm_selection
#print axioms lm_output
#print axioms lm_same_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

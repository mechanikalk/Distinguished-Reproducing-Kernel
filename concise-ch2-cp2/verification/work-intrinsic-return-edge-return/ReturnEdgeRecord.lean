import ReturnEdgeDatum
import ReturnEdgeFreeze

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

/-- All compatible frames now agree at a common two-step return,
    the transverse contact is recovered on the observed motion,
    and the unit is unchanged. -/
theorem er_joint (p : er_process Q e o M) :
    Origin Q o ∧ tr_step Q e o M ∧ pj_axis Q e o ∧
    lm_support Q e ∧ lm_bound Q e ∧ lm_mobile Q e ∧
    er_guard Q e ∧ er_trials Q e o ∧
    (∀ z, sx_next Q (sx_quiet Q e) z ↔ Aligned Q e z) ∧
    sc_read Q e o (fun H => Chain H H) ∧
    lm_echo Q e (Dual Q e true) := by
  have h := er_same_motion.mp p
  have l := er_geometry.mp ⟨M,p⟩
  obtain ⟨g,c⟩ := lm_marked.mp l
  exact ⟨l.1.2.1,(gr_exact.mp h).2.1,l.1.2.2.2.2,l.2.1,l.2.2.1,l.2.2.2,
    er_default l.1 p.2.2.2.1,er_rebuild l,ir_angular g c,
    sc_square (ir_shorten g c).2,(lm_feedback l.1 l.2.1 l.2.2.1).mp l.2.2.2⟩

theorem er_unique {R' : X → X → Prop} (p : er_test Q e o D M) (q : er_test Q a b N R') :
    o=b ∧ (∃ T, Bridge Q Q T ∧ T e a) ∧
    ∀ x y z, D x y → N x z → SameRow Q y z :=
  lm_same_marks (er_marked.mp ⟨_,p⟩) (er_marked.mp ⟨_,q⟩)

theorem er_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∃ o D M, er_test Q e o D M ∧ Equivalent (ProbeHit Q D) (Links K) ∧
        tr_step (ProbeHit Q D) e o M ∧ sc_read (ProbeHit Q D) e o (fun H => Chain H H) ∧
        ∀ x i, ∃ j y t, (j=i+1 ∨ j=i+2) ∧ gr_path M x j y ∧ Radial (ProbeHit Q D) e t ∧
          ProbeHit Q D y t ∧ ∀ z, gr_past (ProbeHit Q D) M x i z → ¬ ProbeHit Q D z t) ∧
      (∃ a D M, er_test (Links K) e a D M) ∧ (∃ b D M, er_test (Links L) e b D M) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), er_datum R ↔ pj_datum R) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
        rf_solution R E A B ↔ (∃ O D M, er_test R E O D M) ∧
          Agree A (Dual R E true) ∧ Agree B (Dual R E false)) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  obtain ⟨o,D,M,u⟩ := er_invert h
  obtain ⟨p,q,_,_,a,b⟩ := rf_again h
  obtain ⟨_,step,_,_,_,_,_,_,_,read,_⟩ := er_joint u.2.2
  refine ⟨⟨o,D,M,u,(lm_output (er_marked.mp ⟨M,u⟩) h).1,step,read,?_⟩,
    er_invert p,er_invert q,a,b,fun _ _ => er_projective,fun _ _ _ _ _ => er_equation,fold⟩
  intro x i
  obtain ⟨j,y,t,win,path,rt,hit,old,_⟩ := er_past (er_same_motion.mp u.2.2) x i
  exact ⟨j,y,t,win,path,rt,hit,old⟩

#print axioms er_joint
#print axioms er_unique
#print axioms er_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

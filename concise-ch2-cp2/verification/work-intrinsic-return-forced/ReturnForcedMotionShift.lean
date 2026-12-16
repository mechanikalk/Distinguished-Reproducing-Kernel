import ReturnForcedMotionOrigin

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

/-- Rotate a single change at the exceptional row onto the axis and
    apply a paired correction. Neither the image nor its direction
    has to be supplied by the original parallel motion. -/
theorem fj_align_motion (sym : ∀ x y, Q x y → Q y x)
    (move : ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (neq : e≠o) :
    ∃ P, Generation.Parallel Q P ∧ P o e := by
  obtain ⟨zero,pin⟩ := fj_projection_zero sym loc proj neq
  obtain ⟨a,ea⟩ := fj_axis_hit loc neq
  have ne : ¬ Origin Q e := fun z => z a ea
  obtain ⟨P,x,p,ox,moved⟩ := move
  obtain ⟨b,D,d,xb,al⟩ := turn x
  have bo : b≠o := by
    intro eq
    have xo := pin x ((d.origin xb).mpr (eq.symm ▸ zero))
    exact moved (xo.symm ▸ (show SameRow Q o o from fun _ => Iff.rfl))
  obtain ⟨i,oi⟩ := d.left o
  have oo : D o o := pin i ((d.origin oi).mp zero) ▸ oi
  obtain ⟨⟨_,_,j,eb⟩,_⟩ := (ge_target ne loc (ge_aligned ne neq loc al)).resolve_left bo
  have s := sx_graph sym zero ne
  have r := parallel_under s.reverse (sc_link sym s j).parallel
  exact ⟨_,parallel_join (transport_parallel d p) r,b,⟨o,x,oo,ox,xb⟩,eb⟩

/-- Match the projection of an arbitrary predecessor of zero to a
    neighbour on the axis. This changes only the incoming argument
    of the trial motion and forces the contact alternative everywhere. -/
theorem fj_calibrate (sym : ∀ x y, Q x y → Q y x)
    (p : Generation.Parallel Q M) (oe : M o e)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (neq : e≠o) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ ex_shift Q e o (Chain U M) := by
  obtain ⟨zero,pin⟩ := fj_projection_zero sym loc proj neq
  obtain ⟨a,ra,ea⟩ := fj_axis_meet sym loc proj neq
  have ne : ¬ Origin Q e := fun z => z _ ea
  obtain ⟨t,top⟩ := p.onto o
  obtain ⟨b,rb,tb⟩ := proj t
  have bo : b≠o := by
    intro eq
    have same : Same Q e t o := eq ▸ tb
    exact zero a (((p.compare ne top oe).mp same a ra).mpr ea)
  have ao : a≠o := fun eq => zero e (eq ▸ sym _ _ ea)
  obtain ⟨⟨A,B,h,ha⟩,_⟩ := (ge_target ne loc ra).resolve_left ao
  obtain ⟨⟨C,F,j,hb⟩,_⟩ := (ge_target ne loc rb).resolve_left bo
  have d := sc_join (rb_shift_back h) j
  have ab : Chain (fun x y => A y x) C a b := ⟨e,ha,hb⟩
  obtain ⟨i,oi⟩ := d.1.1 o
  have oo : Chain (fun x y => A y x) C o o := pin i ((sc_origin d oi).mp zero) ▸ oi
  have s := sx_graph sym zero ne
  have r := parallel_under s.reverse (sc_link sym s d).parallel
  refine ⟨_,_,d,oo,chain_parallel r p,⟨o,oo,oe⟩,?_⟩
  rintro x y ⟨u,xu,uy⟩
  rcases fj_projection_cases sym loc proj neq y with hit|same
  · exact .inr hit
  have ut := (p.compare ne uy top).mpr same
  have ub : Same Q e u b := fun w rw => (ut w rw).trans (tb w rw)
  exact .inl (((r.compare ne xu ab).mpr ub e (.inl rfl)).mpr (sym _ _ ea))

/-- A trial with a single displaced row suffices. All contacts of
    the calibrated motion and its initial unit step are derived. -/
theorem fj_shift (sym : ∀ x y, Q x y → Q y x)
    (move : ∃ P x, Generation.Parallel Q P ∧ P o x ∧ ¬ SameRow Q o x)
    (loc : ge_axis Q e o) (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (neq : e≠o) :
    ∃ M, ex_shift Q e o M := by
  obtain ⟨_,p,oe⟩ := fj_align_motion sym move loc proj turn neq
  obtain ⟨_,_,_,_,m⟩ := fj_calibrate sym p oe loc proj neq
  exact ⟨_,m⟩

#print axioms fj_align_motion
#print axioms fj_calibrate
#print axioms fj_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

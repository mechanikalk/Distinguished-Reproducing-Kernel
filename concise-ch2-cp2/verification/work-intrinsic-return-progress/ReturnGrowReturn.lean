import ReturnGrowDichotomy
import ReturnGrowTurnJoint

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


/-- The displacement has no designated transverse comparison. Only one
    turn is tested against the paired motions. Freezing is still allowed. -/
def gr_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ ge_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∃ f y D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f y ∧
    Aligned Q e y ∧ ge_cross Q e D D)

/-- Each input on the reference axis can reach a different incidence
    row. The test uses no arithmetic or ordering. -/
def gr_return (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  gr_base Q e o M ∧ ∀ x, Radial Q e x → ∃ y, M x y ∧ ¬ SameRow Q x y

theorem gr_local (h : gr_base Q e o M) : ct_axis Q e o := by
  obtain ⟨sym,m,loc,_,f,_,_,_,q,_⟩ := h
  refine ⟨?_,fun _ => ge_target (ex_live_e sym m) loc⟩
  have off := (ex_contact_of sym m q).2 o e m.2.1
  rcases m.2.2 _ _ m.2.1 with oe|⟨t,r,et⟩
  · exact ex_angular sym loc (.inl rfl) fun eq =>
      (off.mp oe) e (.inl rfl) (eq.symm ▸ oe)
  exact ex_angular sym loc r fun eq => (off.mp (eq ▸ sym _ _ et)) t r et

theorem gr_origin (h : gr_base Q e o M) :
    Origin Q o ∧ (∀ x, Origin Q x ↔ x=o) ∧ ∀ x, rb_still Q x ↔ x=o := by
  have r := gr_local h
  obtain ⟨sym,m,_,turn,_⟩ := h
  have a := fun x r' => ct_partner r (x:=x) r'
  exact ⟨ex_origin sym m r.1 a turn,fun x => (ex_classify sym m r.1 a turn x).1,
    ex_stationary sym m r.1 a turn⟩

/-- A positive alternative, without excluded middle. The fixed point
    lies on the reference axis, even when names elsewhere repeat. -/
theorem gr_alternative (h : gr_base Q e o M) :
    (∃ x, Radial Q e x ∧ M x x) ∨ ex_joint Q e o M :=
  (gr_step_or h.1 h.2.1 (gr_local h) h.2.2.2.1).imp id fun step =>
    gr_joint h.1 step h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem gr_base_of (h : ex_joint Q e o M) : gr_base Q e o M := by
  refine ⟨h.1,ex_shift_of h.2.1,h.2.2.1,?_,gr_one_of h⟩
  intro x
  obtain ⟨y,D,d,xy,al,_⟩ := h.2.2.2 x
  exact ⟨y,D,d,xy,al⟩

theorem gr_outputs (sym : ∀ x y, Q x y → Q y x) (p : Generation.Parallel Q M)
    (xy : M x y) (xz : M x z) : SameRow Q y z := by
  have get {t : X} (l : ¬ Origin Q t) := (p.compare l xy xz).mp ident t (.inl rfl)
  intro t
  exact ⟨fun g => (get (fun a => a _ (sym _ _ g))).mp g,
    fun g => (get (fun a => a _ (sym _ _ g))).mpr g⟩

theorem gr_exact : gr_return Q e o M ↔ ex_joint Q e o M := by
  constructor
  · rintro ⟨b,grow⟩
    apply (gr_alternative b).resolve_left
    rintro ⟨x,r,xx⟩
    obtain ⟨y,xy,n⟩ := grow x r
    exact n (gr_outputs b.1 b.2.1.1 xx xy)
  intro h
  refine ⟨gr_base_of h,?_⟩
  intro x _
  obtain ⟨y,xy⟩ := h.2.1.1.total x
  exact ⟨y,xy,ex_free h xy⟩

theorem gr_nostop (h : gr_base Q e o M) :
    gr_return Q e o M ↔ ∀ x, Radial Q e x → ¬ M x x :=
  ⟨fun g _ _ xx => ex_free (gr_exact.mp g) xx (fun _ => Iff.rfl),
    fun f => gr_exact.mpr ((gr_alternative h).resolve_left fun ⟨x,r,xx⟩ => f x r xx)⟩

theorem gr_freeze (h : gr_base Q e o M) :
    ¬ gr_return Q e o M ↔ ∃ x, Radial Q e x ∧ M x x :=
  ⟨fun n => (gr_alternative h).resolve_right fun g => n (gr_exact.mpr g),
    fun ⟨x,r,xx⟩ g => (gr_nostop h).mp g x r xx⟩

#print axioms gr_base
#print axioms gr_return
#print axioms gr_local
#print axioms gr_origin
#print axioms gr_alternative
#print axioms gr_base_of
#print axioms gr_outputs
#print axioms gr_exact
#print axioms gr_nostop
#print axioms gr_freeze
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

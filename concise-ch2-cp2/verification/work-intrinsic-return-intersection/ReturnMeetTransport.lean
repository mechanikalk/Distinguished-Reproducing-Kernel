import ReturnMeetQuiet

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- One point remaining quiet in a direction forces its whole quiet
class to be preserved in both directions by the parallel motion. -/
theorem mt_keep (m : Generation.Parallel Q M) (nk : ¬ Origin Q k)
    (ab : M a b) (xy : M x y) (ka : sx_quiet Q k a) (kb : sx_quiet Q k b) :
    sx_quiet Q k x ↔ sx_quiet Q k y := by
  constructor
  · intro kx t rt yt
    have h : Same Q k x a := fun s rs =>
      ⟨fun h => (kx s rs h).elim,fun h => (ka s rs h).elim⟩
    exact kb _ rt (((m.compare nk xy ab).mp h t rt).mp yt)
  intro ky t rt xt
  have h : Same Q k y b := fun s rs =>
    ⟨fun h => (ky s rs h).elim,fun h => (kb s rs h).elim⟩
  exact ka _ rt (((m.compare nk xy ab).mpr h t rt).mp xt)

/-- If the displaced column hit its old direction it would align with
the reference. A common quiet direction and its isolated column would
then retain both readings, contradicting the contact rule. -/
theorem mt_transport (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (step : ex_shift Q e o M) (self : sx_quiet Q e e) (ek : Q e k)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e) (ky : M k y) : sx_quiet Q k y := by
  intro t rt yt
  have c := (ex_contact_of sym step self).2
  have ey := mt_pin_axis sym axes turn (x:=e) (b:=k)
    (fun z ez zk => ⟨z,.inl (pin _ ez zk).symm,fun _ => Iff.rfl⟩)
    ((c _ _ ky).mp (sym _ _ ek)) rt yt
  apply mt_share sym axes turn step self ek
  intro x ex kx
  obtain ⟨b,xb,bpin⟩ := mt_partner sym axes turn ek pin x
  have xe := ex_reverse sym axes turn ex
  have xk := ex_reverse sym axes turn kx
  have be : sx_quiet Q b e := by
    intro a ra ea
    have u := mt_pin_axis sym axes turn bpin xe ra ea
    exact ex_along sym axes turn u kx k (.inl rfl) ek
  have bk : sx_quiet Q b k := by
    intro a ra ka
    have u := mt_pin_axis sym axes turn bpin xk ra ka
    exact ex_along sym axes turn u ex e (.inl rfl) (sym _ _ ek)
  have live := ex_live (ex_live_e sym step) axes turn
  obtain ⟨z,xz⟩ := step.1.total x
  have q := (mt_keep step.1 (live x) ky xz xk (ex_along sym axes turn ey xe)).mp
    (ex_self sym axes turn self x)
  have bz : sx_quiet Q b z := by
    intro i ri zi
    have u := mt_pin_axis sym axes turn bpin q ri zi
    exact ex e (.inl rfl) ((c x z xz).mpr (ex_along sym axes turn u ex))
  exact (mt_keep step.1 (live b) ky xz bk (ex_along sym axes turn ey be)).mpr bz b (.inl rfl) xb

#print axioms mt_keep
#print axioms mt_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnExcProjection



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


/-- Any returning target gives a return at the reference. Layers
    are invariant under every paired motion in the incidence graph. -/
theorem ex_layer (sym : ∀ x y, Q x y → Q y x) {S : X → Prop}
    (r : sx_layer Q e S) (m : sc_pair Q M N) (xy : M x y) (sx : S x) : S y := by
  have go {k : X} (h : sx_quiet Q k x) : sx_quiet Q k y := by
    intro t rt yt
    obtain ⟨a,ra,xa⟩ := (rb_contact_move (e:=k) sym m xy).mpr ⟨t,rt,yt⟩
    exact h a ra xa
  exact r (fun A => A x → A y) go
    (fun _ _ ⟨z,nz,az,h⟩ => ⟨z,nz,az,go h⟩) sx

theorem ex_angular (sym : ∀ x y, Q x y → Q y x)
    (loc : ge_axis Q e o) (r : Radial Q e t) (no : t≠o) : sx_return Q e := by
  obtain ⟨_,_,S,p,_,w,st,a⟩ := (loc t r).resolve_left no
  obtain ⟨_,u⟩ := ge_follow p w e
  obtain ⟨_,run,et,_⟩ := rb_trace u
  have m := sc_pair_run run p
  have l := sc_layer run
  exact ⟨S,l,ex_layer sym l (rb_shift_back m) et st,fun x h =>
    total_aligned_flip ((m.1.2.2 et x).mpr
      (total_aligned_flip ⟨x,a x h,fun _ => Iff.rfl⟩))⟩

/-- No distinction of the marks is assumed. If e is itself the
    exceptional target, a radial contact supplies a different return. -/
theorem ex_angular_of (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (loc : ge_axis Q e o) : ct_axis Q e o := by
  have m := ex_shift_of step
  refine ⟨?_,fun _ => ge_target (ex_live_e sym m) loc⟩
  obtain ⟨_,_,_,q,_⟩ := step.2.2.1
  have off := (ex_contact_of sym m q).2 o e m.2.1
  rcases m.2.2 _ _ m.2.1 with oe|⟨t,r,et⟩
  · exact ex_angular sym loc (.inl rfl) fun eq =>
      (off.mp oe) e (.inl rfl) (eq.symm ▸ oe)
  exact ex_angular sym loc r fun eq => (off.mp (eq ▸ sym _ _ et)) t r et

#print axioms ex_layer
#print axioms ex_angular
#print axioms ex_angular_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnFibreOptimum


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

/-- The successor contains every old comparison. Each old non-origin
    endpoint receives an optimum outside that whole step. Equal new rows
    determine equal endpoints. Even a batch consisting only of the origin
    has a successor containing a row beyond the step. -/
def fr_next (K : X → X → X → Prop) (e f o : X) (S T : X → Prop) :=
  Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧
  ∃ F : X → X → Prop,
    (∀ x, S x → x≠o → ∃ y, F x y) ∧
    (∀ x y, F x y → S x ∧ x≠o ∧ T y ∧ fr_min K e f o x y ∧
      ∀ z, Growth.Step K S z → ¬ SameRow (Links K) y z) ∧
    (∀ x u y v, F x y → F u v → SameRow (Links K) y v → x=u) ∧
    ∃ y, T y ∧ ∀ z, Growth.Step K S z → ¬ SameRow (Links K) y z

/-- Keep all previous assignments while adding each new optimum to
    the exclusion set. A repeated input need not be detected. -/
theorem fr_batch (r : ReturnsAt K e f o) (h : ca_sentence K) {S : X → Prop}
    (fs : Batch S) (live : ∃ x, S x) : ∃ T, fr_next K e f o S T := by
  let B := Growth.Step K S
  have fb := Release.finite_next r fs
  let P := fun A : X → Prop => ∃ T : X → Prop,
    Batch T ∧ (∀ x, B x → T x) ∧ ∃ F : X → X → Prop,
      (∀ x, A x → x≠o → ∃ y, F x y) ∧
      (∀ x y, F x y → A x ∧ x≠o ∧ T y ∧ fr_min K e f o x y ∧
        ∀ z, B z → ¬ SameRow (Links K) y z) ∧
      (∀ x u y v, F x y → F u v → SameRow (Links K) y v → x=u) ∧
      ∃ y, T y ∧ ∀ z, B z → ¬ SameRow (Links K) y z
  have init : P (fun _ => False) := by
    obtain ⟨x,_⟩ := live
    obtain ⟨a,xx⟩ := Escape.table_value r x x
    have na : a ≠ o := fun eq => (Temperature.diagonal r xx).2.2 (eq.symm ▸ r.spine.origin)
    obtain ⟨y,_,_,fresh⟩ := (ca_extend r).mp h a na B fb
    exact ⟨_,Release.insert y fb,fun _ s => .inl s,fun _ _ => False,
      fun _ s => s.elim,fun _ _ g => g.elim,fun _ _ _ _ g => g.elim,y,.inr rfl,fresh⟩
  have step (A : X → Prop) (a : X) (ih : P A) : P (fun x => A x ∨ x=a) := by
    obtain ⟨T,ft,sub,F,get,read,pin,w,tw,miss⟩ := ih
    rcases ca_origin r a with eq|na
    · refine ⟨T,ft,sub,F,?_,?_,pin,w,tw,miss⟩
      · intro x sx nx
        exact get x (sx.resolve_right (fun xa => nx (xa.trans eq))) nx
      intro x y xy
      exact ⟨.inl (read x y xy).1,(read x y xy).2⟩
    obtain ⟨b,_,leg,fresh⟩ := (ca_extend r).mp h a na T ft
    refine ⟨_,Release.insert b ft,fun z s => .inl (sub z s),
      fun x y => F x y ∨ (x=a ∧ y=b),?_,?_,?_,w,.inl tw,miss⟩
    · rintro x (sx|rfl) nx
      · obtain ⟨y,xy⟩ := get x sx nx
        exact ⟨y,.inl xy⟩
      exact ⟨b,.inr ⟨rfl,rfl⟩⟩
    · rintro x y (xy|⟨rfl,rfl⟩)
      · obtain ⟨ax,nx,ty,p,avoid⟩ := read x y xy
        exact ⟨.inl ax,nx,.inl ty,p,avoid⟩
      exact ⟨.inr rfl,na,.inr rfl,fr_from_leg r na leg,fun z s => fresh z (sub z s)⟩
    rintro x u y v (xy|⟨xa,yb⟩) (uv|⟨ua,vb⟩) row
    · exact pin x u y v xy uv row
    · subst v
      exact (fresh y (read x y xy).2.2.1 (fun z => (row z).symm)).elim
    · subst y
      exact (fresh v (read u v uv).2.2.1 row).elim
    exact xa.trans ua.symm
  obtain ⟨U,finite,same⟩ := fs
  obtain ⟨T,ft,sub,F,get,read,rest⟩ := finite P init step
  refine ⟨T,ft,sub,F,fun x sx => get x ((same x).mp sx),?_,rest⟩
  intro x y xy
  exact ⟨(same x).mpr (read x y xy).1,(read x y xy).2⟩

#print axioms fr_next
#print axioms fr_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

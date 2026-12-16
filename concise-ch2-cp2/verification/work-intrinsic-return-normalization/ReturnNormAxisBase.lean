import ReturnGeoEntry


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

variable {A : (X → X → Prop) → (X → X → Prop) → Prop} {S : X → Prop}
variable {T P R : X → X → Prop}

/-- Each chosen seed has one surviving crossing with the tested action.
    Both ends of the original incident pair may vary. -/
def nr_axis_cross (Q : X → X → Prop)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) (D T : X → X → Prop) :=
  ∀ M N, A M N → ∃ x y z v w t,
    Q x y ∧ M x z ∧ D z v ∧ T y w ∧ N w t ∧ Q v t

def nr_axis_test (Q : X → X → Prop) (e o : X)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N S, A M N ∧ sc_pair Q M N ∧ nr_axis_cross Q A M N ∧
    ge_walk Q e M S a ∧ S a ∧ ∀ x, S x → Radial Q a x

def nr_axis_datum (Q : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ∃ e o A, e≠o ∧ ge_shift Q e o ∧ nr_axis_test Q e o A ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ nr_axis_cross Q A D D

theorem nr_axis_target (live : ¬ Origin Q e) (test : nr_axis_test Q e o A)
    (ra : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a := by
  rcases test a ra with eq|⟨_,_,_,_,p,_,w,sa,ret⟩
  · exact .inl eq
  obtain ⟨_,v⟩ := ge_follow p w e
  obtain ⟨_,run,ea,_⟩ := rb_trace v
  have m := sc_pair_run run p
  refine .inr ⟨⟨_,_,m,ea⟩,?_⟩
  intro b row
  rcases ret b (rb_layer_row (sc_layer run) row sa) with eq|miss
  · exact eq.symm
  exact (live ((sc_origin m ea).mpr (fun t h => miss ⟨t,h,(row t).mp h⟩))).elim

theorem nr_axis_basic (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A) :
    (∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) ∧
    (∀ x, Aligned Q e x → Radial Q e x) ∧
    (¬ ∀ y, Aligned Q e y) ∧ sx_quiet Q e o := by
  obtain ⟨sh,alt⟩ := (ge_shift_iff sym).mp shift
  have live := rb_shift_live sym sh
  obtain ⟨_,_,S,_,p,_,w,se,ret⟩ := (test e (.inl rfl)).resolve_left neq
  obtain ⟨_,v⟩ := ge_follow p w e
  obtain ⟨_,r,_⟩ := rb_trace v
  obtain ⟨f,nf,q⟩ := sx_live live
    ⟨S,sc_layer r,se,fun x hx => ⟨x,ret _ hx,fun _ => Iff.rfl⟩⟩
  have same := (alt f).resolve_left fun ⟨a,ra,hit⟩ => q a ra hit
  refine ⟨fun _ ra => (nr_axis_target live test ra).imp id And.left,?_,
    ge_off sym nf q,fun a ra hit => q a ra ((same a ra).mpr hit)⟩
  rintro x ⟨b,r',row⟩
  rcases r' with rfl|miss
  · exact .inl (((nr_axis_target live test (.inl rfl)).resolve_left neq).2 _ row).symm
  exact .inr fun ⟨w,ew,xw⟩ => miss ⟨w,ew,(row w).mpr xw⟩

#print axioms nr_axis_cross
#print axioms nr_axis_test
#print axioms nr_axis_datum
#print axioms nr_axis_target
#print axioms nr_axis_basic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

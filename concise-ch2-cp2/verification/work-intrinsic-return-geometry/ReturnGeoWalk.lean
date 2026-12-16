import ReturnGeoSpread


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

/-- One edge from e survives the two orders of composition with the
    two actions. Its other endpoint is allowed to depend on the motion. -/
def ge_cross (Q : X → X → Prop) (e : X) (D T : X → X → Prop) :=
  ∀ M N, sc_pair Q M N → ∃ x y v w t,
    Q e x ∧ M e y ∧ D y v ∧ T x w ∧ N w t ∧ Q v t

/-- Advance one point while the quiet layer advances. -/
def ge_walk (Q : X → X → Prop) (e : X) (M : X → X → Prop) (S : X → Prop) (a : X) :=
  ∀ P : (X → Prop) → X → Prop,
    (∀ x, M e x → P (sx_quiet Q e) x) →
    (∀ A x y, P A x → M x y → P (sx_next Q A) y) → P S a

/-- Each radial target gets its own walk. Neither a second target nor
    a commuting square appears in this condition. -/
def ge_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N S, sc_pair Q M N ∧ ge_cross Q e M N ∧
    ge_walk Q e M S a ∧ S a ∧ ∀ x, S x → Radial Q a x

variable {S : X → Prop}

theorem ge_walk_of (w : rb_walk Q e b M S a z) : ge_walk Q e M S a :=
  fun P initial step => w (fun A x _ => P A x)
    (fun _ _ ex _ => initial _ ex)
    (fun _ _ _ _ _ r xt _ => step _ _ _ r xt)

theorem ge_follow (p : sc_pair Q M N) (w : ge_walk Q e M S a) (b : X) :
    ∃ z, rb_walk Q e b M S a z := by
  apply w (fun A x => ∃ y, rb_walk Q e b M A x y)
  · intro x ex
    obtain ⟨z,bz⟩ := p.1.1 b
    exact ⟨z,fun _ start _ => start x z ex bz⟩
  rintro A x u ⟨y,k⟩ xu
  obtain ⟨v,yv⟩ := p.1.1 y
  exact ⟨v,fun P start step => step _ _ _ _ _ (k P start step) xu yv⟩

theorem ge_target (live : ¬ Origin Q e) (loc : ge_axis Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a := by
  rcases loc a ra with eq|⟨_,_,_,p,_,w,sa,ret⟩
  · exact .inl eq
  obtain ⟨_,v⟩ := ge_follow p w e
  obtain ⟨_,run,ea,_⟩ := rb_trace v
  have m := sc_pair_run run p
  refine .inr ⟨⟨_,_,m,ea⟩,?_⟩
  intro b row
  rcases ret b (rb_layer_row (sc_layer run) row sa) with eq|miss
  · exact eq.symm
  exact (live ((sc_origin m ea).mpr (fun t h => miss ⟨t,h,(row t).mp h⟩))).elim

theorem ge_quiet (live : ¬ Origin Q e) (neq : e≠o) (loc : ge_axis Q e o) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  obtain ⟨_,_,S,p,_,w,se,ret⟩ := (loc e (.inl rfl)).resolve_left neq
  obtain ⟨_,v⟩ := ge_follow p w e
  obtain ⟨_,r,_⟩ := rb_trace v
  exact sx_live live ⟨S,sc_layer r,se,fun x hx => ⟨x,ret _ hx,fun _ => Iff.rfl⟩⟩

theorem ge_aligned (live : ¬ Origin Q e) (neq : e≠o) (loc : ge_axis Q e o)
    (al : Aligned Q e x) : Radial Q e x := by
  obtain ⟨b,r,row⟩ := al
  rcases r with rfl|miss
  · exact .inl (((ge_target live loc (.inl rfl)).resolve_left neq).2 _ row).symm
  exact .inr fun ⟨w,ew,xw⟩ => miss ⟨w,ew,(row w).mpr xw⟩

#print axioms ge_cross
#print axioms ge_walk
#print axioms ge_axis
#print axioms ge_walk_of
#print axioms ge_follow
#print axioms ge_target
#print axioms ge_quiet
#print axioms ge_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

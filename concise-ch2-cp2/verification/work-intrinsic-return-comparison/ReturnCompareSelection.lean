import ReturnCompareLaw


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- With the marked geometry given, a pair of observable tables exists,
    is unique entrywise and passes both power tests at once. -/
theorem rv_forced (h : rf_law Q e o) :
    ∃ K L, rf_observe Q e K L ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      (∀ C D, rf_observe Q e C D ↔ Agree C K ∧ Agree D L) ∧
      ∀ x a, x≠o → IntrinsicSum Q x a o →
        ∃ t d z, Projective.form Q e true x x t ∧ K x x d ∧ L a x z ∧
          Projective.times Q e d z e ∧ ∀ m n : Nat,
          (Projective.power Q e t m d ∧
            ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔ (m=3 ∧ n=3) := by
  obtain ⟨_,_,_,⟨K,L,obs⟩,rule⟩ := rf_signed h
  obtain ⟨k,l⟩ := (rule K L).mp obs
  refine ⟨K,L,obs,k,l,?_,fun _ _ nx xa => rf_degree (rf_forward h).1 obs nx xa⟩
  intro C D
  apply (rule C D).trans
  constructor
  · rintro ⟨c,d⟩
    exact ⟨fun x y z => (c x y z).trans (k x y z).symm,
      fun x y z => (d x y z).trans (l x y z).symm⟩
  rintro ⟨c,d⟩
  exact ⟨fun x y z => (c x y z).trans (k x y z),
    fun x y z => (d x y z).trans (l x y z)⟩

/-- Any total correspondence preserving either table preserves both
    versions of the test, without assuming either test holds. -/
theorem rv_either (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (one : ir_carry T K C ∨ ir_carry T L D') :
    (rv_return K ↔ rv_return C) ∧ (rv_closed K ↔ rv_closed C) := by
  have k : ir_carry T K C := (dy_pair h j left right one).2.1
  exact ⟨rv_transport left right k (rv_bridge_functional h) (rv_bridge_functional j),
    rv_closed_transport left right k⟩

/-- Conditional classification. Even matching the reciprocal table
    alone detects the same class. No source satisfying the test is used
    unless supplied by the hypothesis on the first solution. -/
theorem rv_class (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (t : rv_return K) :
    (rv_return C ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
      (∀ y, ∃ x, G x y) ∧ ir_carry G K C) ∧
    (rv_return C ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
      (∀ y, ∃ x, G x y) ∧ ir_carry G L D') := by
  have pair := (rv_main j).trans (dy_tables h j ((rv_main h).mp t))
  constructor
  · constructor
    · intro u
      obtain ⟨G,d,_,_,m,_⟩ := pair.mp u
      exact ⟨G,d.left,d.right,m⟩
    rintro ⟨_,l,r,m⟩
    exact (rv_either h j l r (.inl m)).1.mp t
  constructor
  · intro u
    obtain ⟨G,d,_,_,_,m,_⟩ := pair.mp u
    exact ⟨G,d.left,d.right,m⟩
  rintro ⟨_,l,r,m⟩
  exact (rv_either h j l r (.inr m)).1.mp t

#print axioms rv_forced
#print axioms rv_either
#print axioms rv_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

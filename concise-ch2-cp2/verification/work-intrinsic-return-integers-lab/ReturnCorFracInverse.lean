import ReturnCorFracClosure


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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

/-- A paired inverse is represented using a positive denominator. Multiplying
    the equation a b = 1 by a gives (a a) b = a on each fixed axis. -/
theorem cor_invert (s : Start Q e f o) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (i : T a a')
    (inv : Times Q e f a b e) (inv' : Times R E F a' b' E) :
    ∃ W, cor_part Q e f o R E F O W ∧ (∀ {x y}, T x y → W x y) ∧ W b b' := by
  have p := s.1.spine
  have q := t.1.spine
  have na := Temperature.live_right p (cx_ab s inv) p.unit
  have na' := Temperature.live_right q (cx_ab t inv') q.unit
  obtain ⟨_,_,dd,aa,aa'⟩ := cor_mul p q m i i
  exact ⟨_,cor_frac_part s t m,fun h => cor_frac_embed p q m h,
    _,_,a,a',dd,i,⟨a,a,(m.2.2.1 i).1,aa⟩,
    p.product_nonzero na na aa,q.product_nonzero na' na' aa',
    p.associate aa inv (p.unit_right (product_axes inv).1),
    q.associate aa' inv' (q.unit_right (product_axes inv').1)⟩

#print axioms cor_invert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


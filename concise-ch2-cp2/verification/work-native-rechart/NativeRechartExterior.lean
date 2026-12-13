import NativeRechartMoves

/-! Generate a label by shifts and centered motions in either column. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def PointShear (Q : X → X → Prop) (e o x y u : X) :=
  ∃ a w, PointScale Q e o a y w ∧ PointShift Q o x w u

structure ExteriorClosed (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) : Prop where
  seed : A e f e
  first : ∀ {x y z a u t}, A x y z → PointScale Q e o a x u →
    PointScale Q e o a z t → A u y t
  second : ∀ {x y z a v t}, A x y z → PointScale Q e o a y v →
    PointScale Q e o a z t → A x v t
  left : ∀ {x y z u}, A x y z → PointShear Q e o x y u → A u y z
  right : ∀ {x y z v}, A x y z → PointShear Q e o y x v → A x v z

def Exterior (Q : X → X → Prop) (e f o x y z : X) :=
  ∀ A, ExteriorClosed Q e f o A → A x y z

theorem point_shear (p : Spine Q e f o) (x y u : X) :
    PointShear Q e o x y u ↔ AlongColumn Q e x y u :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (point_scale p _ _ _) (point_shift p _ _ _)

theorem exterior_closed (p : Spine Q e f o) (A : X → X → X → Prop) :
    ExteriorClosed Q e f o A ↔ StablePair Q e f A := by
  constructor
  · intro h
    exact ⟨h.seed,
      fun s u t => h.first s ((point_scale p _ _ _).mpr u) ((point_scale p _ _ _).mpr t),
      fun s v t => h.second s ((point_scale p _ _ _).mpr v) ((point_scale p _ _ _).mpr t),
      fun s u => h.left s ((point_shear p _ _ _).mpr u),
      fun s v => h.right s ((point_shear p _ _ _).mpr v)⟩
  intro h
  exact ⟨h.seed,
    fun s u t => h.first s ((point_scale p _ _ _).mp u) ((point_scale p _ _ _).mp t),
    fun s v t => h.second s ((point_scale p _ _ _).mp v) ((point_scale p _ _ _).mp t),
    fun s u => h.left s ((point_shear p _ _ _).mp u),
    fun s v => h.right s ((point_shear p _ _ _).mp v)⟩

theorem exterior_iff (p : Spine Q e f o) (x y z : X) :
    Exterior Q e f o x y z ↔ GeneratedPair Q e f x y z :=
  ⟨fun h A m => h A ((exterior_closed p A).mpr m),
   fun h A m => h A ((exterior_closed p A).mp m)⟩

#print axioms PointShear
#print axioms ExteriorClosed
#print axioms Exterior
#print axioms point_shear
#print axioms exterior_closed
#print axioms exterior_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

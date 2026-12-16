import ReturnTriangleJoint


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

theorem tg_preserve (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (b : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y')
    (k : gp_grid Q e f R E F T u u') (l : gp_grid Q e f R E F T v v')
    (same : tg_side Q e b x y u v) : tg_side R E b x' y' u' v' := by
  obtain ⟨w,a,c⟩ := same
  obtain ⟨_,r⟩ := gp_grid_total s t m w
  exact ⟨_,(gp_spread s t m b g j r).mp a,(gp_spread s t m b k l r).mp c⟩

theorem tg_transfer (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (b : Bool)
    (h : Projective.pairing Q e x y o) (n : ¬ Projective.pairing Q e x z o)
    (r : ∀ i, tg_side Q e i o x o x ∧ tg_side Q e i o y o z ∧
      Projective.domain Q e i x y ∧ Projective.domain Q e i x z)
    (k : tg_side Q e b x y x z) :
    ∃ x y z, Projective.pairing R E x y O ∧ ¬ Projective.pairing R E x z O ∧
      (∀ i, tg_side R E i O x O x ∧ tg_side R E i O y O z ∧
        Projective.domain R E i x y ∧ Projective.domain R E i x z) ∧
      tg_side R E b x y x z := by
  have a := gp_zero s t m
  have g := gp_grid_axis s t m a
  obtain ⟨_,d⟩ := gp_grid_total s t m x
  obtain ⟨_,j⟩ := gp_grid_total s t m y
  obtain ⟨_,l⟩ := gp_grid_total s t m z
  refine ⟨_,_,_,(gp_grid_pair s t m d j a).mp h,
    fun hit => n ((gp_grid_pair s t m d l a).mpr hit),?_,tg_preserve s t m b d j d l k⟩
  intro i
  obtain ⟨p,q,u,v⟩ := r i
  exact ⟨tg_preserve s t m i g d g d p,tg_preserve s t m i g j g l q,
    (gp_domain s t m i d j).mp u,(gp_domain s t m i d l).mp v⟩

#print axioms tg_preserve
#print axioms tg_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnCorOrder
import ReturnGeneratedQuadratic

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


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Evaluate a common linear expression in two oriented roots. Coefficient
    pairs live in the old comparison and can have several presentations. -/
def cor_quad (Q : X → X → Prop) (e f r : X) (R : Y → Y → Prop) (E F r' : Y)
    (T : X → Y → Prop) (x : X) (y : Y) : Prop :=
  ∃ a b i j u v, T a i ∧ T b j ∧ Times Q e f b r u ∧ Times R E F j r' v ∧
    Plus Q e f a u x ∧ Plus R E F i v y

theorem cor_quad_sum (p : Spine Q e f o)
    (br : Times Q e f b r i) (dr : Times Q e f d r j)
    (l : Plus Q e f a i x) (m : Plus Q e f c j y) (n : Plus Q e f x y z)
    (ac : Plus Q e f a c u) (bd : Plus Q e f b d v) :
    ∃ w, Times Q e f v r w ∧ Plus Q e f u w z := by
  obtain ⟨w,wr⟩ := p.product bd.1 (product_axes br).2
  obtain ⟨t,ut⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ac.1 (product_axis wr)
  have eq := p.incidence.single p.moves (p.plus_medial l m ac (p.right_dist bd br dr wr) ut) n
  exact ⟨w,wr,eq ▸ ut⟩

theorem cor_quad_opp (p : Spine Q e f o)
    (br : Times Q e f b r i) (l : Plus Q e f a i x) (n : Plus Q e f x y o)
    (ac : Plus Q e f a c o) (bd : Plus Q e f b d o) :
    ∃ w, Times Q e f d r w ∧ Plus Q e f c w y := by
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr bd).2.1
  obtain ⟨w,wr⟩ := p.product rd (product_axes br).2
  have iw := p.right_dist bd br wr (p.times_zero_left (product_axes br).2)
  exact ⟨w,wr,cx_negative_add p ac iw n l⟩

theorem cor_quad_times (s : Start Q e f o)
    (rr : Times Q e f r r q)
    (br : Times Q e f b r i) (dr : Times Q e f d r j)
    (l : Plus Q e f a i x) (m : Plus Q e f c j y) (n : Times Q e f x y z)
    (ac : Times Q e f a c u) (bd : Times Q e f b d v)
    (ad : Times Q e f a d t) (bc : Times Q e f b c w)
    (vq : Times Q e f v q k) (uk : Plus Q e f u k g) (tw : Plus Q e f t w h) :
    ∃ l, Times Q e f h r l ∧ Plus Q e f g l z := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  obtain ⟨_,tr⟩ := p.product (product_axis ad) (product_axes rr).1
  obtain ⟨_,wr⟩ := p.product (product_axis bc) (product_axes rr).1
  obtain ⟨_,hr⟩ := p.product tw.1 (product_axes rr).1
  obtain ⟨_,gh⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin uk.1 (product_axis hr)
  have diag := product_rectangle p ab br dr bd rr vq
  have left := commute_reassociate p ad dr tr
  have right := ab (commute_reassociate p (ab bc) br wr)
  have eq := p.incidence.rays.single
    (ge_quad_product p l m ac diag left right uk (p.right_dist tw tr wr hr) gh) n
  exact ⟨_,hr,eq ▸ gh⟩

#print axioms cor_quad
#print axioms cor_quad_sum
#print axioms cor_quad_opp
#print axioms cor_quad_times
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

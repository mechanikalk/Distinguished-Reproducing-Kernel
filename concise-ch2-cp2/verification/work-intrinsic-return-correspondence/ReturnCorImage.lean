import ReturnCorStable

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
/-- Coverage uses only finite construction in one of the planes. At an
    inverse or a root, existence of the partner follows from the earlier
    sign and equality tests before any larger comparison is requested. -/
theorem cor_image (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O)
    (i : cb_constructible Q e f o x) :
    ∃ y, cor_compatible Q e f o R E F O x y ∧ cb_constructible R E F O y := by
  have m := cor_stable s t
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves q.incidence q.moves
  refine i (fun x => ∃ y, cor_compatible Q e f o R E F O x y ∧ cb_constructible R E F O y)
    ⟨O,m.1,cb_zero⟩ ⟨E,m.2.1,cb_one⟩ ?_ ?_ ?_ ?_ ?_
  · rintro a b c ⟨_,u,cu⟩ ⟨_,v,cv⟩ l
    obtain ⟨_,z⟩ := g.sum_exists q.origin (m.2.2.1 u).2.1 (m.2.2.1 v).2.1
    exact ⟨_,m.2.2.2.1 u v l z,cb_add cu cv z⟩
  · rintro a b ⟨_,u,cu⟩ l
    obtain ⟨_,_,z⟩ := cx_mirror q (m.2.2.1 u).2
    exact ⟨_,m.2.2.2.2.1 u l z,cb_neg cu z⟩
  · rintro a b c ⟨_,u,cu⟩ ⟨_,v,cv⟩ l
    obtain ⟨_,z⟩ := q.product (m.2.2.1 u).2.1 (m.2.2.1 v).2.1
    exact ⟨_,m.2.2.2.2.2.1 u v l z,cb_mul cu cv z⟩
  · rintro a b ⟨j,u,cu⟩ l
    have nz : ¬ Origin R j := by
      intro jj
      have ao := cor_single q p (cor_flip m) (q.pin jj ▸ u : cor_compatible Q e f o R E F O a O) m.1
      exact Temperature.live_right p (cx_ab s l) p.unit (ao.symm ▸ p.origin)
    obtain ⟨_,_,_,z,_⟩ := q.two_sided_inverse (m.2.2.1 u).2.1 nz
    exact ⟨_,cor_inv s t u l z,cb_inv cu z⟩
  rintro a b ⟨_,u,cu⟩ pos l
  have pa : SquareValue Q e f a := ⟨_,_,norm_square_fixed p pos,l⟩
  obtain ⟨_,pr,rr⟩ := cor_sqrt k t ((m.2.2.2.2.2.2 u).mp pa)
  exact ⟨_,cor_root h s k t u pos pr l rr,cb_root cu pr rr⟩

#print axioms cor_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

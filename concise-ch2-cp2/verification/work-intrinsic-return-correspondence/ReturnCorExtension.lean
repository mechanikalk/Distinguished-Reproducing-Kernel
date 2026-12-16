import ReturnCorQuadratic
import ReturnCorScale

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
/-- Adjoin nonnegative roots together. There is no nonsquare test and no
    choice of a basis. This also covers zero and already represented roots. -/
theorem cor_adjoin (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (ar : T q q')
    (pr : SquareValue Q e f r) (ps : SquareValue R E F r')
    (rr : Times Q e f r r q) (ss : Times R E F r' r' q') :
    ∃ W, cor_part Q e f o R E F O W ∧ (∀ {x y}, T x y → W x y) ∧ W r r' := by
  have p := s.1.spine
  have l := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have w := Seed.moves l.incidence l.moves
  have ra := norm_square_fixed p pr
  have rb := norm_square_fixed l ps
  have lift {a b} (i : T a b) : cor_quad Q e f r R E F r' T a b :=
    ⟨a,o,b,O,o,O,i,m.1,p.times_zero_left ra.1,l.times_zero_left rb.1,
      g.plus_zero (m.2.2.1 i).1.1 p.origin,w.plus_zero (m.2.2.1 i).2.1 l.origin⟩
  refine ⟨cor_quad Q e f r R E F r' T,?_,@lift,
    ⟨o,e,O,E,r,r',m.1,m.2.1,p.unit_left ra.1,l.unit_left rb.1,
    g.commute p.origin (g.plus_zero ra.1 p.origin),w.commute l.origin (w.plus_zero rb.1 l.origin)⟩⟩
  refine ⟨lift m.1,lift m.2.1,?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨_,_,_,_,_,_,a,b,c,d,u,v⟩
    exact ⟨(m.2.2.1 a).1.add p ((m.2.2.1 b).1.product p ra c (cx_ab s c)) u u,
      (m.2.2.1 a).2.add l ((m.2.2.1 b).2.product l rb d (cx_ab t d)) v v⟩
  · rintro _ _ _ _ _ _ ⟨_,_,_,_,_,_,a,b,i,j,u,v⟩ ⟨_,_,_,_,_,_,c,d,x,y,z,b₁⟩ add add'
    obtain ⟨_,_,ac,ac₁,ac₂⟩ := cor_sum p l m a c
    obtain ⟨_,_,bd,bd₁,bd₂⟩ := cor_sum p l m b d
    obtain ⟨_,qr,sum⟩ := cor_quad_sum p i x u z add ac₁ bd₁
    obtain ⟨_,qr',sum'⟩ := cor_quad_sum l j y v b₁ add' ac₂ bd₂
    exact ⟨_,_,_,_,_,_,ac,bd,qr,qr',sum,sum'⟩

  · rintro _ _ _ _ ⟨_,_,_,_,_,_,a,b,i,j,u,v⟩ neg neg'
    obtain ⟨_,_,an⟩ := cx_mirror p (m.2.2.1 a).1
    obtain ⟨_,_,an'⟩ := cx_mirror l (m.2.2.1 a).2
    obtain ⟨_,_,bn⟩ := cx_mirror p (m.2.2.1 b).1
    obtain ⟨_,_,bn'⟩ := cx_mirror l (m.2.2.1 b).2
    obtain ⟨_,qr,sum⟩ := cor_quad_opp p i u neg an bn
    obtain ⟨_,qr',sum'⟩ := cor_quad_opp l j v neg' an' bn'
    exact ⟨_,_,_,_,_,_,m.2.2.2.2.1 a an an',m.2.2.2.2.1 b bn bn',qr,qr',sum,sum'⟩
  · rintro _ _ _ _ _ _ ⟨_,_,_,_,_,_,a,b,i,j,u,v⟩ ⟨_,_,_,_,_,_,c,d,x,y,z,b₁⟩ mul mul'
    obtain ⟨_,_,ac,ac₁,ac₂⟩ := cor_mul p l m a c
    obtain ⟨_,_,bd,bd₁,bd₂⟩ := cor_mul p l m b d
    obtain ⟨_,_,ad,ad₁,ad₂⟩ := cor_mul p l m a d
    obtain ⟨_,_,bc,bc₁,bc₂⟩ := cor_mul p l m b c
    obtain ⟨_,_,sc,sc₁,sc₂⟩ := cor_mul p l m bd ar
    obtain ⟨_,_,di,di₁,di₂⟩ := cor_sum p l m ac sc
    obtain ⟨_,_,cr,cr₁,cr₂⟩ := cor_sum p l m ad bc
    obtain ⟨_,qr,sum⟩ := cor_quad_times s rr i x u z mul ac₁ bd₁ ad₁ bc₁ sc₁ di₁ cr₁
    obtain ⟨_,qr',sum'⟩ := cor_quad_times t ss j y v b₁ mul' ac₂ bd₂ ad₂ bc₂ sc₂ di₂ cr₂
    exact ⟨_,_,_,_,_,_,di,cr,qr,qr',sum,sum'⟩
  rintro _ _ ⟨_,_,_,_,_,_,a,b,i,j,u,v⟩
  exact ⟨cor_quad_pos h s k t m ar a b pr ps rr ss i j u v,
    cor_quad_pos k t h s (cor_flip m) ar a b ps pr ss rr j i v u⟩

#print axioms cor_adjoin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

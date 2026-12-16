import ReturnCorSigns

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
theorem cor_scale_sign (s : Start Q e f o) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (ar : T d d') (br : T b b')
    (pr : SquareValue Q e f r) (ps : SquareValue R E F r')
    (rr : Times Q e f r r d) (ss : Times R E F r' r' d')
    (bu : Times Q e f b r u) (bv : Times R E F b' r' u')
    (pos : SquareValue Q e f u) : SquareValue R E F u' := by
  have p := s.1.spine
  have q := t.1.spine
  have rr₀ : Radial Q e o := zero_axis p.origin
  have ss₀ : Radial R E O := zero_axis q.origin
  rcases axis_split p (product_axes rr).1 rr₀ with l|l
  · subst r
    have zz := q.times_zero_left ss₀
    have zd := p.incidence.rays.single rr (p.times_zero_left rr₀)
    have zv : d' = O := cor_single p q m (zd ▸ ar) m.1
    have sz := ordered_heat_root_unique q (cx_ab t) ps ⟨O,O,adjoint_zero q,zz⟩ (zv ▸ ss) zz
    have uz := q.incidence.rays.single bv (sz.symm ▸ q.times_zero_right (m.2.2.1 br).2.1 :
      Times R E F b' r' O)
    exact uz.symm ▸ (show SquareValue R E F O from ⟨O,O,adjoint_zero q,zz⟩)
  have g := Seed.moves p.incidence p.moves
  have le := norm_mul_iff p (unit_central (cx_ab s)) pr (fun a => l (p.pin a))
    (p.times_zero_right (product_axes rr).1) (cx_ab s bu)
  have z := g.commute p.origin (g.plus_zero (m.2.2.1 br).1.1 p.origin)
  have bp := (cor_gap p z).mp (le.mp ⟨u,pos,g.commute p.origin (g.plus_zero (product_axis bu) p.origin)⟩)
  exact square_product q (unit_central (cx_ab t)) ((m.2.2.2.2.2.2 br).mp bp) ps bv

/-- The sign of a + b r can be read entirely on the old pairing. Its
    nontrivial test compares a² with b² d, where d = r² is already paired. -/
theorem cor_quad_pos (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (ar : T d d') (ia : T a a') (ib : T b b')
    (pr : SquareValue Q e f r) (ps : SquareValue R E F r')
    (rr : Times Q e f r r d) (ss : Times R E F r' r' d')
    (bu : Times Q e f b r u) (bv : Times R E F b' r' u')
    (su : Plus Q e f a u x) (sv : Plus R E F a' u' x') :
    SquareValue Q e f x → SquareValue R E F x' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨_,_,ca,aa,aa'⟩ := cor_mul p q m ia ia
  obtain ⟨_,_,cb,bb,bb'⟩ := cor_mul p q m ib ib
  obtain ⟨_,_,cd,bd,bd'⟩ := cor_mul p q m cb ar
  have cu := (m.2.2.1 ib).1.product p (norm_square_fixed p pr) bu (cx_ab s bu)
  have cv := (m.2.2.1 ib).2.product q (norm_square_fixed q ps) bv (cx_ab t bv)
  exact cor_sign_sum h s k t (m.2.2.1 ia).1 cu (m.2.2.1 ia).2 cv (m.2.2.2.2.2.2 ia)
    ⟨cor_scale_sign s t m ar ib pr ps rr ss bu bv,
      cor_scale_sign t s (cor_flip m) ar ib ps pr ss rr bv bu⟩
    aa (product_rectangle p (cx_ab s) bu bu bb rr bd)
    aa' (product_rectangle q (cx_ab t) bv bv bb' ss bd')
    (cor_le p q m ca cd) (cor_le p q m cd ca) su sv

#print axioms cor_scale_sign
#print axioms cor_quad_pos
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

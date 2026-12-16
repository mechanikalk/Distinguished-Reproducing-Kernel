import ReadingReturn
import ReadingSpin

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Unit multiplication preserves the same squared tolerance and all
   the marks. No uniform selection of products is needed. -/
theorem unit_ball (h : FactorGeometry Q e f o) (m₀ : Mobile Q e f i)
    (nj : NormGraph Q e f j e) (ht : Positive Q e t)
    (xj : Times Q e f x j u) (yj : Times Q e f y j v)
    (near : Ball Q e x y t) : Ball Q e u v t := by
  have p := h.spine
  obtain ⟨_,d,bd⟩ := (Continuity.ball_iff m₀ ((m₀.panel.times_iff _ _ _).mpr yj).1 ht).mp near
  obtain ⟨_,dj⟩ := p.product ((m₀.panel.plus_iff _ _ _).mpr d).2.1 (norm_input nj)
  exact ball_from m₀ (p.right_dist d yj dj xj)
    (bound_mul m₀ bd (bound_exact m₀ nj) dj (p.unit_right (pos_axis m₀ ht)))

theorem multiplied_end (h : FactorGeometry Q e f o) (m₀ : Mobile Q e f i)
    (nj : NormGraph Q e f j e) (xj : Times Q e f x j y) (p : End Q e U x) :
    End Q e (Spin Q e j U) y := by
  intro t ht
  apply tail_map (at_end p ht)
  rintro n _ test u ⟨v,uv,vu⟩
  exact unit_ball h m₀ nj ht ((m₀.panel.times_iff _ _ _).mp vu) xj (test _ uv)

theorem spin_samples (h : FactorGeometry Q e f o) (m₀ : Mobile Q e f i)
    (rj : Radial Q e j) (speed : FastGraph Q e U) (smp : Samples Q e U) :
    Samples Q e (Spin Q e j U) := by
  intro n mn
  obtain ⟨u,vu⟩ := smp n mn
  obtain ⟨_,uj⟩ := h.spine.product (map_sample_axis m₀ speed mn vu) rj
  exact ⟨_,_,vu,(m₀.panel.times_iff _ _ _).mpr uj⟩

/- Reconstruct a full point from two recurring scalar readings. The
   occurrences need not be at common indices, even for the same radius. -/
theorem assemble (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (turn : Basis.Turning Q e f i)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) (s : Plus Q e f i j o)
    (speed : FastGraph Q e U) (first : Recurs Q e A U a)
    (second : Recurs Q e A (Spin Q e j U) b)
    (ib : Times Q e f i b u) (sum : Plus Q e f a u x) : End Q e U x := by
  have p := h.spine
  have ni : NormGraph Q e f i e := ⟨_,adjoint_conjugate p h.anchor ai,ab ij⟩
  have flip := spin_fast turn (adjoint_conjugate p h.anchor (ai.reverse p)) (ab ij) speed
  have left := recurs_end h g m₀ speed first
  have right := multiplied_end h m₀ ni (ab ib) (recurs_end h g m₀ flip second)
  have lim := add_end m₀ left right sum
  intro t ht
  apply tail_map (at_end lim ht)
  intro n mn test z uz
  have rz := map_sample_axis m₀ speed mn uz
  obtain ⟨v,w,d⟩ := cartesian_exists p ab ⟨j,ai,ij,s⟩ rz
  obtain ⟨_,zj⟩ := p.product rz ai.1
  obtain ⟨ra,rb⟩ := (Cartesian.components p ab ai ij s zj).mp d
  obtain ⟨_,iw,add⟩ := d.value
  exact test _ ⟨_,_,⟨z,uz,(reading_iff h g).mpr ra⟩,
    ⟨w,⟨_,⟨_,uz,(m₀.panel.times_iff _ _ _).mpr zj⟩,(reading_iff h g).mpr rb⟩,
      (m₀.panel.times_iff _ _ _).mpr (ab iw)⟩,add⟩

#print axioms unit_ball
#print axioms multiplied_end
#print axioms spin_samples
#print axioms assemble
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

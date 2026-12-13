import NativeNormDraw
import NativeNormDifference

/-! A difference of two measured ratios characterizes the fixed scalars. Two such differences give precisely the coordinates reconstructed from the three reference readings. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

def DrawReal (L : X → X → X → Prop) (x : X) :=
  ∃ a b, DrawNorm L a ∧ DrawNorm L b ∧ DrawRead L DrawAdd a x b

def DrawParts (L : X → X → X → Prop) (i x a b : X) :=
  DrawReal L a ∧ DrawReal L b ∧ ∃ u, DrawRead L DrawMultiply i b u ∧ DrawRead L DrawAdd a u x

def DrawCoordinates (L : X → X → X → Prop) (i : X) :=
  ∀ x, DrawValues L x ↔ ∃ a b, DrawParts L i x a b ∧
    ∀ r s, DrawParts L i x r s → r=a ∧ s=b

theorem norm_draw_real (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (x : X) :
    DrawReal L x ↔ Adjoint Q e f x x := by
  have p := d.1.geometry.spine
  have add (a b : X) := ((matches_drawings d v).add a x b).trans
    ((measured_iff.mpr d).arithmetic.plus a x b)
  constructor
  · rintro ⟨_,_,ha,hb,s⟩
    exact norm_fixed_gap p (norm_square_fixed p ((norm_draw d v _).mp ha))
      (norm_square_fixed p ((norm_draw d v _).mp hb)) ((add _ _).mp s)
  intro h
  obtain ⟨_,_,sa,sb,s⟩ := norm_difference p h
  exact ⟨_,_,(norm_draw d v _).mpr sa,(norm_draw d v _).mpr sb,(add _ _).mpr s⟩

theorem norm_draw_parts (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (i x a b : X) :
    DrawParts L i x a b ↔ Adjoint Q e f a a ∧ Adjoint Q e f b b ∧
      ∃ u, Times Q e f i b u ∧ Plus Q e f a u x := by
  have k := matches_drawings d v
  have r := (measured_iff.mpr d).arithmetic
  exact and_congr (norm_draw_real d v a) (and_congr (norm_draw_real d v b)
    (exists_congr fun u => and_congr ((k.mul i b u).trans (r.times i b u))
      ((k.add a u x).trans (r.plus a u x))))


variable (d : DualTests Q e f o) (v0 : PencilMeasure Q e f o L)
include d v0

theorem norm_cartesian (i x a b : X) :
    DrawParts L i x a b ↔ Cartesian Q e f i x a b :=
  (norm_draw_parts d v0 i x a b).trans
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.realPart,h.imagPart,h.value⟩⟩

theorem norm_phase (i : X) : TablePhase L i ↔ AxialPhase Q e f o i :=
  (table_phase_image d.1.geometry (sight_row_graph d v0) i).trans
    (phase_image_iff d.1.geometry.spine d.1.geometry.anchor)

theorem norm_triangle (phase : TablePhase L i) (x a b : X) :
    DrawParts L i x a b ↔ TableCoordinates L i x a b := by
  have h := d.1.geometry
  have c : Abelian Q e f := dilation_order h.spine h.anchor d.2
  exact (norm_cartesian d v0 _ _ _ _).trans (table_coordinates h (sight_row_graph d v0)
    c ((norm_phase d v0 i).mp phase)).symm

theorem norm_coordinates (phase : TablePhase L i) : DrawCoordinates L i := by
  have h := d.1.geometry
  have c : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have ph := (norm_phase d v0 i).mp phase
  intro x
  apply (draw_axis d v0 x).trans
  constructor
  · intro rx
    obtain ⟨_,_,k⟩ := cartesian_exists h.spine c ph rx
    exact ⟨_,_,(norm_cartesian d v0 _ _ _ _).mpr k,
      fun _ _ j => Cartesian.unique h.spine c ph ((norm_cartesian d v0 _ _ _ _).mp j) k⟩
  rintro ⟨_,_,g,_⟩
  exact ((norm_cartesian d v0 _ _ _ _).mp g).radial

theorem norm_build (phase : TablePhase L i) (ha : DrawReal L a) (hb : DrawReal L b) :
    DrawUnique L (fun x => DrawParts L i x a b) := by
  obtain ⟨_,hi,_⟩ := (norm_phase d v0 i).mp phase
  obtain ⟨_,k,u⟩ := cartesian_point d.1.geometry.spine hi.radial
    ((norm_draw_real d v0 a).mp ha) ((norm_draw_real d v0 b).mp hb)
  exact ⟨_,(draw_axis d v0 _).mpr k.radial,(norm_cartesian d v0 _ _ _ _).mpr k,
    fun _ j => u _ ((norm_cartesian d v0 _ _ _ _).mp j)⟩

#print axioms DrawReal
#print axioms DrawParts
#print axioms DrawCoordinates
#print axioms norm_draw_real
#print axioms norm_draw_parts
#print axioms norm_cartesian
#print axioms norm_phase
#print axioms norm_triangle
#print axioms norm_coordinates
#print axioms norm_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

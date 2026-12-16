import NativeTriangleMotion

/-! Comparing just the column indexed by the unit and the corresponding
column at its image suffices to commute the image with every cube.
The argument uses no injectivity of cubing. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {D : X → X → Prop}

theorem cube_motion_axis (p : Spine Q e f o) (ai : Adjoint Q e f i j)
    (ij : Times Q e f i j e)
    (k : ∀ {x y z}, Times Q e f i x y → Dual Q e true x e z → Dual Q e true y i z)
    {a z : X} (az : Cube Q e a z) : CommutesAt Q e f i z := by
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,aa,a3⟩ := id az
  have re : Radial Q e e := .inl rfl
  obtain ⟨x,ex⟩ := ops.solve p.origin re aa.1
  have rx := ((add _ _ _).mpr ex).2.1
  obtain ⟨y,ix⟩ := p.product ai.radial rx
  obtain ⟨t,yj⟩ := p.product (product_axis ix) ai.1
  obtain ⟨b,et⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) (product_axis yj)
  have src : Projective.form Q e true x e a := ⟨_,p.unit_pair rx,(add _ _ _).mpr ex⟩
  have dst : Projective.form Q e true y i b :=
    ⟨_,line_pair p (product_axis ix) ai yj,(add _ _ _).mpr et⟩
  obtain ⟨_,bb⟩ := p.product et.1 et.1
  obtain ⟨w,b3⟩ := p.product (product_axis bb) et.1
  have bw : Cube Q e b w := ⟨_,(mul _ _ _).mpr bb,(mul _ _ _).mpr b3⟩
  obtain rfl := compact_single p (k ix ⟨_,src,az⟩) ⟨_,dst,bw⟩
  obtain ⟨_,bi⟩ := p.product et.1 ai.radial
  have ia := conjugate_sum p ij ix yj et ex bi
  obtain ⟨_,zi⟩ := p.product (product_axis b3) ai.radial
  exact ⟨_,commute_cube p bi ia bb b3 ((mul _ _ _).mp aa) ((mul _ _ _).mp a3) zi,zi⟩

theorem cube_motion (h : FactorGeometry Q e f o) (ai : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (d : Bridge Q Q D) (r : ∀ {a b}, D a b → Radial Q a b)
    (di : D e i) (k : Transport (Dual Q e true) D) :
    ∀ {a z}, Cube Q e a z → CommutesAt Q e f i z := by
  have p := h.spine
  have motion := phase_parallel p d r
  intro a z az
  refine cube_motion_axis p ai ij ?_ az
  intro x y w xy t
  exact (k.2.2 (p.parallel_at motion (p.bridge_pin d) di xy) di _).mp t

#print axioms cube_motion_axis
#print axioms cube_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

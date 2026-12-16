import NativeIntrinsicTestDual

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

/-! Equal products bx and yb give equal ordered norms. Centrality is needed
only for norms, and the translated product equality holds without it. -/

theorem conjugate_norm (p : Spine Q e f o) (m : NormsCentral Q e f)
    (nb : ¬ Origin Q b) (l : Times Q e f b x z) (r : Times Q e f y b z)
    (ax : Adjoint Q e f x u) (ay : Adjoint Q e f y v) (xx : Times Q e f x u a) :
    Times Q e f y v a := by
  obtain ⟨k,ab⟩ := adjoint_exists p (product_axes l).1
  have nk : ¬ Origin Q k := by
    intro hz
    obtain rfl := p.pin hz
    exact nb ((adjoint_unique p (ab.reverse p) (adjoint_zero p)).symm ▸ p.origin)
  obtain ⟨_,bb⟩ := p.product ab.radial ab.1
  obtain ⟨_,yy⟩ := p.product ay.radial ay.1
  obtain ⟨_,uk⟩ := p.product ax.1 ab.1
  obtain ⟨_,kv⟩ := p.product ab.1 ay.1
  obtain rfl := adjoint_unique p (ab.product p ax l uk) (ay.product p ab r kv)
  obtain ⟨_,ba⟩ := p.product (product_axis bb) (product_axis xx)
  obtain ⟨_,byy⟩ := p.product (product_axis bb) (product_axis yy)
  have lhs := square_combine p m ax bb xx l uk ba
  have rhs := square_combine p m ab yy bb r kv (m ab bb (product_axis yy) byy)
  obtain rfl := p.incidence.rays.single lhs rhs
  exact cancel_factor p.incidence.rays (p.product_nonzero nb nk bb) byy ba ▸ yy

theorem conjugate_translate (p : Spine Q e f o)
    (l : Times Q e f b x z) (r : Times Q e f y b z)
    (s : Plus Q e f x e i) (t : Plus Q e f y e j) :
    ∃ w, Times Q e f b i w ∧ Times Q e f j b w := by
  have rb := (product_axes l).1
  obtain ⟨_,bi⟩ := p.product rb s.1
  obtain ⟨_,jb⟩ := p.product t.1 rb
  have eq := (Seed.moves p.incidence p.moves).single p.origin
    (p.left_dist s l (p.unit_right rb) bi) (p.right_dist t r (p.unit_left rb) jb)
  exact ⟨_,bi,eq.symm ▸ jb⟩

#print axioms conjugate_norm
#print axioms conjugate_translate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

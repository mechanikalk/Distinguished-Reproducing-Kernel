import NativeAxialSelectionOrbit
import NativeAxialSelectionRotation
import NativeAxialSelectionEquilateral
import NativeAxialSelectionTrace

/-! When one quarter turn commutes with all represented norms, its inner conjugates are again quarter turns. A bound of two on their images makes it central. -/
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

theorem phase_conjugate (p : Spine Q e f o)
    (co : ∀ {b k t}, Adjoint Q e f b k → Times Q e f b k t → CommutesAt Q e f i t)
    (q : AxialPhase Q e f o i) (nb : ¬ Origin Q b)
    (bi : Times Q e f b i z) (yb : Times Q e f y b z) : AxialPhase Q e f o y := by
  obtain ⟨j,a,ij,s⟩ := q
  have rb := (product_axes bi).1
  have ry := (product_axes yb).1
  obtain ⟨k,bk⟩ := adjoint_exists p rb
  obtain ⟨v,yv⟩ := adjoint_exists p ry
  obtain ⟨_,kb⟩ := p.product bk.1 rb
  obtain ⟨_,it,ti⟩ := co (bk.reverse p) kb
  have kz := mul_chain p kb bi ti
  obtain ⟨_,ky⟩ := p.product bk.1 ry
  obtain ⟨_,ik⟩ := p.product a.radial bk.1
  obtain rfl := p.cancel_right nb (p.associate ky yb kz) (p.associate ik kb it)
  obtain ⟨_,vb⟩ := p.product yv.1 rb
  obtain ⟨_,bj⟩ := p.product rb a.1
  obtain rfl := adjoint_unique p ((bk.reverse p).product p yv ky vb)
    (a.product p (bk.reverse p) ik bj)
  have zj := p.associate bi ij (p.unit_right rb)
  obtain ⟨_,yv'⟩ := p.product ry yv.1
  have uv := p.cancel_right nb (p.associate yv' vb (mul_chain p yb bj zj)) (p.unit_left rb)
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ry yv.1
  obtain ⟨_,ub⟩ := p.product sum.1 rb
  have eq := (Seed.moves p.incidence p.moves).single p.origin (p.right_dist sum yb vb ub)
    (p.left_dist s bi bj (p.times_zero_right rb))
  exact ⟨_,yv,uv ▸ yv',p.cancel_right nb (eq ▸ ub) (p.times_zero_left rb) ▸ sum⟩

def TwoPhases (Q : X → X → Prop) (e : X) :=
  ∃ i j, PhaseImage Q e i ∧ PhaseImage Q e j ∧ i≠j ∧
    ∀ x, PhaseImage Q e x → x=i ∨ x=j

theorem phase_centre (p : Spine Q e f o) (anc : Anchor Q e)
    (q : AxialPhase Q e f o i) (r : Radial Q e j)
    (only : ∀ x, PhaseImage Q e x → x=i ∨ x=j)
    (co : ∀ {b k t}, Adjoint Q e f b k → Times Q e f b k t → CommutesAt Q e f i t) :
    ScalarCentre Q e f i := by
  intro b z ib
  obtain ⟨ri,rb⟩ := product_axes ib
  obtain ⟨_,bi⟩ := p.product rb ri
  have c := orbit_collapse p r (x:=i) (by
    intro b z nb bi
    obtain ⟨x,_,xb,_⟩ := p.divide_right (product_axes bi).1 nb (product_axis bi)
    have h := phase_conjugate p co q nb bi xb
    rcases only x ((phase_image_iff p anc).mpr h) with a|a
    · exact .inl (a ▸ xb)
    exact .inr (a ▸ xb)) bi
  exact p.incidence.rays.single c ib ▸ bi

#print axioms phase_conjugate
#print axioms TwoPhases
#print axioms phase_centre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import NativeTriangleBase

/-! A common right factor of norm one cancels against its adjoint in each pairing term. These correspondences preserve both projective readings before scalar commutation. -/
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


def RightScale (Q : X → X → Prop) (e f i x y : X) :=
  ∃ a b r s, Grid Q e f a b x ∧ Times Q e f a i r ∧ Times Q e f b i s ∧ Grid Q e f r s y

theorem RightScale.axis (p : Spine Q e f o) (m : Times Q e f x i y) :
    RightScale Q e f i x y :=
  ⟨x,o,y,o,p.row_zero (product_axes m).1,m,p.times_zero_left (product_axes m).2,
    p.row_zero (product_axis m)⟩

theorem right_pairing (p : Spine Q e f o) (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) :
    Transport (Projective.pairing Q e) (RightScale Q e f i) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,a⟩ := p.product g.1 ai.radial
    obtain ⟨_,b⟩ := p.product g.2.1 ai.radial
    obtain ⟨_,k⟩ := p.incidence.make p.moves (product_axis a) (product_axis b)
    exact ⟨_,_,_,_,_,g,a,b,k⟩
  · intro y
    have ni := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ij) p.unit).1
    obtain ⟨_,_,k⟩ := p.cover y
    obtain ⟨_,r,a,_⟩ := p.divide_right ai.radial ni k.1
    obtain ⟨_,s,b,_⟩ := p.divide_right ai.radial ni k.2.1
    obtain ⟨_,g⟩ := p.incidence.make p.moves r s
    exact ⟨_,_,_,_,_,g,a,b,k⟩
  rintro x y u v ⟨_,_,_,_,gx,a,b,gu⟩ ⟨_,_,_,_,gy,r,s,gv⟩ z
  obtain ⟨_,l⟩ := adjoint_exists p gy.1
  obtain ⟨_,k⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,jl⟩ := p.product ai.1 l.1
  obtain ⟨_,jk⟩ := p.product ai.1 k.1
  obtain ⟨_,al⟩ := p.product gx.1 l.1
  obtain ⟨_,bk⟩ := p.product gx.2.1 k.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis al) (product_axis bk)
  have left := pair_grid p gx gy l k al bk sum
  have right := pair_grid p gu gv (l.product p ai r jl) (k.product p ai s jk)
    (p.associate a (p.inverse_undo ij jl) al) (p.associate b (p.inverse_undo ij jk) bk) sum
  exact ⟨fun h => pair_unique p left h ▸ right,fun h => pair_unique p right h ▸ left⟩

theorem right_transport (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) : Transport A (RightScale Q e f i) := by
  have t := right_pairing h.spine ai ij
  exact form_to_reading h vA ⟨t.1,t.2.1,fun l r _ =>
    exists_congr fun _ => and_congr (t.2.2 l r _) Iff.rfl⟩

theorem right_isometry (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) :
    ∃ D, Transport A D ∧ ∀ {x y}, Times Q e f x i y → D x y :=
  ⟨_,right_transport h vA ai ij,RightScale.axis h.spine⟩

#print axioms RightScale
#print axioms RightScale.axis
#print axioms right_pairing
#print axioms right_transport
#print axioms right_isometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

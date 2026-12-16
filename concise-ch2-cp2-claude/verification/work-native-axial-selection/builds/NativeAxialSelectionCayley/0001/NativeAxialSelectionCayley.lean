import NativeAxialSelectionTrace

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

/-! From a=1+x, b=1−x and ac=b we obtain ca=b and a unit c. The
identity (1+c)a=2 then recovers commutation with x by cancellation. -/

theorem cayley_sum (p : Spine Q e f o) (s : Plus Q e f x y z)
    (l : CommutesAt Q e f t x) (r : CommutesAt Q e f t y) : CommutesAt Q e f t z := by
  obtain ⟨_,tx,xt⟩ := l
  obtain ⟨_,ty,yt⟩ := r
  have rt := (product_axes tx).1
  obtain ⟨_,tz⟩ := p.product rt s.1
  obtain ⟨_,zt⟩ := p.product s.1 rt
  have eq := p.incidence.single p.moves (p.left_dist s tx ty tz) (p.right_dist s xt yt zt)
  exact ⟨_,tz,eq.symm ▸ zt⟩

theorem cayley_mate (p : Spine Q e f o) (aStar : Adjoint Q e f a b)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (ab : CommutesAt Q e f a b)
    (ac : Times Q e f a c b) : Times Q e f c a b ∧ ∃ j, Adjoint Q e f c j ∧ Times Q e f c j e := by
  obtain ⟨_,aa⟩ := p.product aStar.radial aStar.radial
  obtain ⟨_,r,ca⟩ := commute_factor p na ac ⟨_,aa,aa⟩ ab
  obtain rfl := p.incidence.rays.single r ac
  have rc := (product_axes ac).2
  obtain ⟨j,cj⟩ := adjoint_exists p rc
  obtain ⟨_,jb⟩ := p.product cj.1 aStar.1
  obtain rfl := adjoint_unique p (aStar.product p cj ac jb) (aStar.reverse p)
  obtain ⟨_,unit⟩ := p.product rc cj.1
  have ok := p.associate unit jb ca
  exact ⟨ca,j,cj,p.cancel_right nb ok (p.unit_left aStar.1) ▸ unit⟩

theorem skew_commute (p : Spine Q e f o) (rt : Radial Q e t)
    (h : ∀ {i j}, Adjoint Q e f i j → Times Q e f i j e → CommutesAt Q e f t i)
    (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o) : CommutesAt Q e f t x := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,ex⟩ := ops.sum_exists p.origin re ax.radial
  obtain ⟨b,ey⟩ := ops.sum_exists p.origin re ax.1
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  have sum := p.plus_medial ex ey two xy (ops.plus_zero two.1 p.origin)
  have nd : ¬ Origin Q d := fun hd => p.not_two ⟨d,hd,two⟩
  have adj := (adjoint_unit p).add p ax ex ey
  have live {a b : X} (s : Plus Q e f a b d) (u : Adjoint Q e f a b) : ¬ Origin Q a := by
    intro hz
    obtain rfl := p.pin hz
    obtain rfl := adjoint_unique p u (adjoint_zero p)
    exact nd ((ops.single p.origin (ops.plus_zero (zero_axis p.origin) p.origin) s) ▸ p.origin)
  have na := live sum adj
  have nb := live (ops.commute p.origin sum) (adj.reverse p)
  have one {u : X} (ru : Radial Q e u) : CommutesAt Q e f u e :=
    ⟨_,p.unit_right ru,p.unit_left ru⟩
  obtain ⟨_,aa⟩ := p.product ex.1 ex.1
  have ab := commute_remainder p sum ⟨_,aa,aa⟩ (cayley_sum p two (one ex.1) (one ex.1))
  obtain ⟨_,rc,ac,_⟩ := p.divide_left ex.1 na ey.1
  obtain ⟨ca,_,cj,unit⟩ := cayley_mate p adj na nb ab ac
  obtain ⟨_,ec⟩ := ops.sum_exists p.origin re rc
  obtain ⟨_,prod⟩ := p.product ec.1 ex.1
  obtain rfl := ops.single p.origin (p.right_dist ec (p.unit_left ex.1) ca prod) sum
  have ne := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr prod) nd).1
  exact commute_remainder p ex (one rt) (commute_factor p ne prod
    (cayley_sum p ec (one rt) (h cj unit)) (cayley_sum p two (one rt) (one rt)))

#print axioms cayley_sum
#print axioms cayley_mate
#print axioms skew_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

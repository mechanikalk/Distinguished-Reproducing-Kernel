import NativeTranslationDual

/-! The coordinatewise adjoint transposes the pairing and both signed tables, leaving every output label unchanged. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


theorem twin_pivot (p : Spine Q e f o) : Twin Q e f e e :=
  ⟨e,o,e,o,p.row_zero (.inl rfl),p.row_zero (.inl rfl),adjoint_unit p,adjoint_zero p⟩

theorem twin_pair_flip (p : Spine Q e f o) (c : Abelian Q e f)
    (r : Twin Q e f x u) (s : Twin Q e f y v)
    (t : Projective.pairing Q e x y z) : Projective.pairing Q e v u z := by
  obtain ⟨_,_,_,_,gx,gu,i,j⟩ := r
  obtain ⟨_,_,_,_,gy,gv,k,l⟩ := s
  obtain ⟨_,m⟩ := p.product gx.1 gv.1
  obtain ⟨_,n⟩ := p.product gx.2.1 gv.2.1
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis m) (product_axis n)
  have eq := pair_unique p (pair_grid p gx gy k l m n add) t
  exact eq ▸ pair_grid p gv gu (i.reverse p) (j.reverse p) (c m) (c n) add

theorem twin_form_flip (p : Spine Q e f o) (c : Abelian Q e f)
    (r : Twin Q e f x u) (s : Twin Q e f y v) (b : Bool) (z : X) :
    Projective.form Q e b x y z ↔ Projective.form Q e b v u z :=
  exists_congr fun _ => and_congr
    ⟨twin_pair_flip p c r s,twin_pair_flip p c (s.reverse p) (r.reverse p)⟩ Iff.rfl

theorem twin_dual_flip (p : Spine Q e f o) (c : Abelian Q e f)
    (r : Twin Q e f x u) (s : Twin Q e f y v) (b : Bool) (z : X) :
    Dual Q e b x y z ↔ Dual Q e b v u z :=
  exists_congr fun a => and_congr (twin_form_flip p c r s b a) Iff.rfl

#print axioms twin_pivot
#print axioms twin_pair_flip
#print axioms twin_form_flip
#print axioms twin_dual_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

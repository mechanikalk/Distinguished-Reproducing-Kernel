import NativeAxialSelectionDual

/-! A unit probe converts a third reading into a trace by ordered right multiplication with its adjoint. -/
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

variable {d : X}

theorem third_product (p : Spine Q e f o) (ij : Times Q e f i j e)
    (xu : Times Q e f x u a) (xj : Times Q e f x j b) (iu : Times Q e f i u c) :
    Times Q e f b c a := by
  have ni := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ij) p.unit).1
  obtain ⟨_,_,_,_,ji,only⟩ := p.two_sided_inverse (product_axes ij).1 ni
  obtain rfl := only _ (.inl ij)
  exact p.associate xj (p.inverse_undo ji iu) xu

theorem third_metric (p : Spine Q e f o) (ai : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (ax : Adjoint Q e f x u) (xu : Times Q e f x u a)
    (xj : Times Q e f x j b) (iu : Times Q e f i u c) (sign : Bool) (q t : X) :
    metric Q e sign x i q t ↔ metric Q e sign b e q t := by
  have same {x y u v a} (l : Projective.pairing Q e x y a) (r : Projective.pairing Q e u v a)
      (z : X) : Projective.form Q e sign x y z ↔ Projective.form Q e sign u v z := by
    refine exists_congr fun _ => and_congr ?_ Iff.rfl
    exact ⟨fun k => pair_unique p l k ▸ r,fun k => pair_unique p r k ▸ l⟩
  have bc := ax.product p (ai.reverse p) xj iu
  have xx := same (line_pair p ax.radial ax xu)
    (line_pair p bc.radial bc (third_product p ij xu xj iu))
  have ii := same (line_pair p ai.radial ai ij) (p.unit_pair (.inl rfl))
  have xi := same (line_pair p ax.radial ai xj) (p.unit_pair bc.radial)
  refine exists_congr fun _ => and_congr ?_ (exists_congr fun _ => and_congr Iff.rfl
    (exists_congr fun _ => and_congr (xi _) Iff.rfl))
  exact exists_congr fun _ => and_congr (xx _) (exists_congr fun _ => and_congr (ii _) Iff.rfl)

theorem third_label (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (ax : Adjoint Q e f x u) (xu : Times Q e f x u a)
    (xj : Times Q e f x j b) (iu : Times Q e f i u c) (z : X) : A x i z ↔ A b e z := by
  have eq (q t : X) := (h.arithmetic.compact x i q t).trans
    ((third_metric h.spine ai ij ax xu xj iu true q t).trans (h.arithmetic.compact b e q t).symm)
  rcases vA with k|k
  · exact (k _ _ _).trans ((exists_congr fun _ => eq z _).trans (k _ _ _).symm)
  exact (k _ _ _).trans ((exists_congr fun _ => eq _ z).trans (k _ _ _).symm)

theorem third_reading (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (ax : Adjoint Q e f x u) (ay : Adjoint Q e f y v)
    (xu : Times Q e f x u a) (yv : Times Q e f y v a)
    (xj : Times Q e f x j b) (iu : Times Q e f i u c)
    (yj : Times Q e f y j d) (iv : Times Q e f i v w)
    (tr : Plus Q e f b c s) (tr' : Plus Q e f d w t) :
    (∃ z, A x i z ∧ A y i z) ↔ s=t := by
  have p := h.spine
  refine Iff.trans (exists_congr fun z =>
    and_congr (third_label h vA ai ij ax xu xj iu z) (third_label h vA ai ij ay yv yj iv z)) ?_
  exact marks_coefficients h vA (ax.product p (ai.reverse p) xj iu)
    (ay.product p (ai.reverse p) yj iv)
    (third_product p ij xu xj iu) (third_product p ij yv yj iv) tr tr'

#print axioms third_product
#print axioms third_metric
#print axioms third_label
#print axioms third_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

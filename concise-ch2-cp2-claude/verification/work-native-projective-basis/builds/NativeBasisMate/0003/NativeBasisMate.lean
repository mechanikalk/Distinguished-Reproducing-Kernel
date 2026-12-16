import NativeBasisNear
import NativeBasisSoundPair
import NativeBasisExprBase

/-! The mate of a nonzero fraction is obtained by scaling the
negative numerator by the denominator, then dividing by the squared
norm of the numerator. At zero we can use any positive denominator. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Sound (Pair)
variable {A B : IntegerTerm}
namespace Basic
variable (h : Basic Q e f i)
include h

theorem square_mark (lit : LiteralPoint Q e f x) (xx : Times Q e f x x z) :
    Projective.Mark Q e z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  rcases h.signed_cases lit with o|m|⟨y,m,_,o,s⟩
  · exact (p.full_rays r pr).single (h.times_zero (zero_axis o) o) xx ▸
      (Projective.Mark.zero o)
  · exact ((h.positive_mark_iff z).mpr (h.mark_product m m xx)).1
  · obtain ⟨_,xy⟩ := p.product_exists r pr (h.signed_axis lit) m.axis
    obtain ⟨_,yy⟩ := p.product_exists r pr m.axis m.axis
    have a := p.left_dist r pr h.no_box s xx xy (h.times_zero (h.signed_axis lit) o)
    have b := p.left_dist r pr h.no_box s (h.drawing_comm xy) yy (h.times_zero m.axis o)
    have eq := p.cancel o (p.commute o a) b
    exact ((h.positive_mark_iff z).mpr (h.mark_product m m (eq.symm ▸ yy))).1

theorem pair_norm (val : Pair Q e f i A B x) :
    ∃ z, IntegerTerm.Draw Q e f (.add (.mul A A) (.mul B B)) z ∧
      Projective.Mark Q e z ∧ NormGraph Q e f x z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,b,_,ha,hb,ib,s⟩ := val
  have ca := h.signed_fixed (h.int_literal ha)
  have cb := h.signed_fixed (h.int_literal hb)
  obtain ⟨_,aa⟩ := p.product_exists r pr ca.1 ca.1
  obtain ⟨_,bb⟩ := p.product_exists r pr cb.1 cb.1
  obtain ⟨_,ab⟩ := p.sum_exists ho (product_axis aa) (product_axis bb)
  exact ⟨_,⟨_,⟨_,ha,_,ha,aa⟩,_,⟨_,hb,_,hb,bb⟩,ab⟩,
    h.panel.mark_add (h.square_mark (h.int_literal ha) aa) (h.square_mark (h.int_literal hb) bb)
      ((h.panel.plus_iff _ _ _).mpr ab),
    h.imag_norm ca cb ib s aa bb ab⟩

theorem polar_multiply (md : PositiveMark Q e f d) (dx : Times Q e f d x a)
    (nx : NormGraph Q e f a z) (ad : Times Q e f a d b) (mate : Mate Q e x y)
    (edge : Q x y) : ¬ Origin Q z ∧ ∃ w, Opposite Q e f b w ∧ Times Q e f z y w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨u,cu,ua⟩ := nx
  obtain ⟨_,cx⟩ := p.conjugate_exists r mate.1
  have du := (p.conj_times r (h.mark_conj md) cx cu).mp dx
  obtain ⟨_,ym,opp⟩ := (cx.2.2 _ mate.2.1).mp ((h.symmetric x y).mp edge)
  obtain ⟨_,uy⟩ := p.product_exists r pr cu.2.1 mate.2.1
  obtain ⟨_,dn⟩ := p.product_exists r pr md.axis (product_axis ym)
  have eq := p.mul_assoc r pr h.no_box du (h.drawing_comm ym) uy dn
  obtain ⟨_,ho,neg⟩ := p.mul_neg_one r pr opp (eq.symm ▸ dn)
  have az := (p.product_nonzero r pr dx).mpr ⟨h.mark_nonzero md,fun hz => hz y edge⟩
  have uz : ¬ Origin Q u := by
    intro hu
    have q := p.conj_involutive r pr h.no_box cu
    exact az (r.functional p.grid r.origin p.make (h.zero_fixed hu) q ▸ hu)
  obtain ⟨w,zy⟩ := p.product_exists r pr (product_axis ua) mate.2.1
  obtain ⟨_,out⟩ := p.product_exists r pr cu.1 (product_axis uy)
  have eq' := p.mul_assoc r pr h.no_box (h.drawing_comm ua) uy zy out
  exact ⟨(p.product_nonzero r pr ua).mpr ⟨uz,az⟩,w,⟨_,ho,p.left_dist r pr h.no_box neg ad
    (eq'.symm ▸ out) (h.times_zero cu.1 ho)⟩,zy⟩

#print axioms square_mark
#print axioms pair_norm
#print axioms polar_multiply
end Basic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis

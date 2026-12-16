import NativeTriangleTrace
import NativeTriangleThird

/-! The ordered recovery formula multiplies half the trace on the right by the origin spread. Central norms allow the opposite order as well. -/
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

variable {M N D : X → X → Prop}

variable {q0 q1 t0 t1 : X}

/- Clearing the doubled denominator sends one half to the original
denominator and the scaled coordinate to twice the coordinate. -/
theorem formula_clear (p : Spine Q e f o) (two : Plus Q e f e e u)
    (den : Times Q e f d u v) (half : Plus Q e f k k e)
    (inv : Times Q e f t0 d e) (mul : Times Q e f a t0 b) (twice : Plus Q e f a a t) :
    Times Q e f k v d ∧ Times Q e f b v t := by
  have ops := Seed.moves p.incidence p.moves
  have rd := (product_axes den).1
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr half).1
  have dd := p.left_dist two (p.unit_right rd) (p.unit_right rd) den
  obtain ⟨_,kd⟩ := p.product rk rd
  obtain ⟨_,kv⟩ := p.product rk (product_axis den)
  obtain ⟨_,bv⟩ := p.product (product_axis mul) (product_axis den)
  have bd := p.inverse_undo_right inv mul
  exact ⟨ops.single p.origin (p.left_dist dd kd kd kv)
    (p.right_dist half kd kd (p.unit_left rd)) ▸ kv,
    ops.single p.origin (p.left_dist dd bd bd bv) twice ▸ bv⟩

theorem formula_complement (h : FactorGeometry Q e f o)
    (m1 : RowMeasure Q e f o x e q1 t1) (half : Plus Q e f k k e)
    (sum : Plus Q e f k b t1) : Plus Q e f q1 b k := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,s⟩ := (h.arithmetic.compact _ _ _ _).mp m1
  obtain ⟨_,v⟩ := ops.sum_exists p.origin ((add _ _ _).mpr sum).2.1 s.2.1
  have eq := ops.cancel p.origin (add_chain p sum v ((add _ _ _).mp s)) half
  exact eq ▸ ops.commute p.origin v

theorem ordered_formula (h : FactorGeometry Q e f o)
    (ax : Adjoint Q e f x u) (xu : Times Q e f x u n) (r : HalfTrace Q e f x a)
    (m0 : RowMeasure Q e f o o x q0 t0) (m1 : RowMeasure Q e f o x e q1 t1)
    (half : Plus Q e f k k e) (mul : Times Q e f a t0 b) :
    ¬ Origin Q t0 ∧ Plus Q e f k b t1 ∧ Plus Q e f q1 b k := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,t,g,tr,twice⟩ := r
  obtain rfl := adjoint_unique p g ax
  obtain ⟨d,en⟩ := ops.sum_exists p.origin re (product_axis xu)
  have xx : Projective.form Q e true x x d := ⟨_,line_pair p ax.radial ax xu,(add _ _ _).mpr en⟩
  have inv := ((measure_balance p h.anchor (origin_form p o) xx (origin_form p x)
    (form_origin p x) (p.unit_left en.1) (p.unit_left re)).mp m0).1
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr inv) p.unit).1
  obtain ⟨_,two⟩ := ops.sum_exists p.origin re re
  have ee := p.unit_form two
  obtain ⟨_,den⟩ := p.product en.1 two.1
  obtain ⟨_,_,_,_,xe,ex,cross,et,last⟩ := marks_expand p ax xu tr
  have target := ((measure_balance p h.anchor xx ee xe ex den cross).mp m1).1
  obtain ⟨kv,bv⟩ := formula_clear p two den half inv mul twice
  have dt := ops.commute p.origin (add_chain p (ops.commute p.origin et) en last)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin ((add _ _ _).mpr half).1 (product_axis mul)
  obtain ⟨_,prod⟩ := p.product sum.1 (product_axis den)
  have eq := ops.single p.origin (p.right_dist sum kv bv prod) dt
  have nz := p.product_nonzero (compact_live p h.anchor xx) (compact_live p h.anchor ee) den
  have val := p.cancel_right nz (eq ▸ prod) target
  exact ⟨live,val ▸ sum,formula_complement h m1 half (val ▸ sum)⟩

theorem first_formula (h : FactorGeometry Q e f o) (m : NormsCentral Q e f)
    (ax : Adjoint Q e f x u) (xu : Times Q e f x u n) (r : HalfTrace Q e f x a)
    (m0 : RowMeasure Q e f o o x q0 t0) (m1 : RowMeasure Q e f o x e q1 t1)
    (half : Plus Q e f k k e) (mul : Times Q e f t0 a b) :
    ¬ Origin Q t0 ∧ Plus Q e f k b t1 ∧ Plus Q e f q1 b k := by
  have p := h.spine
  obtain ⟨_,prod⟩ := p.product (product_axes mul).2 (product_axes mul).1
  have eq := p.incidence.rays.single (fixed_centre p m (r.fixed p) prod) mul
  exact ordered_formula h ax xu r m0 m1 half (eq ▸ prod)

#print axioms formula_clear
#print axioms formula_complement
#print axioms ordered_formula
#print axioms first_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

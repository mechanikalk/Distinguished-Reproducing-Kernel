import NativeIntrinsicTestDual

/-! Ordered readings from the origin and to the unit recover the two coefficients x x* and x + x*. No interchange of the norm factors is needed. -/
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


def TwoMarks (A : X → X → X → Prop) (e o x y : X) :=
  (∃ a, A o x a ∧ A o y a) ∧ ∃ b, A x e b ∧ A y e b

def SamePolynomial (Q : X → X → Prop) (e f x y : X) :=
  ∃ u v a b, Adjoint Q e f x u ∧ Adjoint Q e f y v ∧
    Times Q e f x u a ∧ Times Q e f y v a ∧ Plus Q e f x u b ∧ Plus Q e f y v b

theorem marks_expand (p : Spine Q e f o) (adj : Adjoint Q e f x u)
    (norm : Times Q e f x u a) (tr : Plus Q e f x u b) :
    ∃ i j w k, Projective.form Q e true x e i ∧ Projective.form Q e true e x j ∧
      Times Q e f i j w ∧ Plus Q e f e b k ∧ Plus Q e f k a w := by
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,ex⟩ := ops.sum_exists p.origin (.inl rfl) adj.radial
  obtain ⟨_,eu⟩ := ops.sum_exists p.origin (.inl rfl) adj.1
  obtain ⟨_,eb⟩ := ops.sum_exists p.origin (.inl rfl) tr.1
  obtain ⟨_,prod⟩ := p.product ex.1 eu.1
  exact ⟨_,_,_,_,⟨_,p.unit_pair adj.radial,(add _ _ _).mpr ex⟩,
    ⟨_,line_pair p (.inl rfl) adj (p.unit_left adj.1),(add _ _ _).mpr eu⟩,
    prod,eb,gap_expand p ex eu prod tr eb norm⟩

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem marks_equal (m : ∀ q t, RowMeasure Q e f o x y q t ↔ RowMeasure Q e f o u v q t) :
    ∃ a, A x y a ∧ A u v a := by
  obtain ⟨q,t,r,_⟩ := h.arithmetic.values x y
  rcases vA with l|l
  · exact ⟨q,(l _ _ _).mpr ⟨t,r⟩,(l _ _ _).mpr ⟨t,(m _ _).mp r⟩⟩
  exact ⟨t,(l _ _ _).mpr ⟨q,r⟩,(l _ _ _).mpr ⟨q,(m _ _).mp r⟩⟩

theorem marks_origin (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y b) :
    (∃ z, A o x z ∧ A o y z) ↔ a=b := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨i,ei⟩ := ops.sum_exists p.origin (.inl rfl) xx.1
  have fx : Projective.form Q e true x x i := ⟨a,xx,(add _ _ _).mpr ei⟩
  constructor
  · rintro ⟨_,k,l⟩
    obtain ⟨_,d,ed⟩ := origin_denominator h vA (pair_zero_left p x)
      (origin_form p o) fx (p.unit_left ei.1) k l
    exact (ops.cancel p.origin ei ((add _ _ _).mp ed)).trans (pair_unique p d yy)
  rintro rfl
  have fy : Projective.form Q e true y y i := ⟨a,yy,(add _ _ _).mpr ei⟩
  apply marks_equal h vA
  intro q t
  have bal {w} (g : Projective.form Q e true w w i) :=
    measure_balance p h.anchor (origin_form p o) g (origin_form p w) (form_origin p w)
      (p.unit_left ei.1) (p.unit_left (.inl rfl)) (q:=q) (t:=t)
  exact (bal fx).trans (bal fy).symm

theorem marks_target (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y a)
    (xi : Projective.form Q e true x e i) (xj : Projective.form Q e true e x j)
    (yk : Projective.form Q e true y e k) (yl : Projective.form Q e true e y l)
    (prod : Times Q e f i j b) (prod' : Times Q e f k l c) :
    (∃ z, A x e z ∧ A y e z) ↔ b=c := by
  have p := h.spine
  obtain ⟨u,eu⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) xx.1
  have g {w} (d : Projective.pairing Q e w w a) : Projective.form Q e true w w u :=
    ⟨a,d,(p.incidence.projective_plus p.moves _ _ _).mpr eu⟩
  obtain ⟨_,r,ee,_⟩ := form_value p true e e
  obtain ⟨_,den⟩ := p.product eu.1 r
  constructor
  · rintro ⟨_,v,w⟩
    obtain ⟨_,_,m,_⟩ := h.arithmetic.values x e
    obtain ⟨_,pm⟩ := shared_ratio h vA m v w
    have m' := (h.arithmetic.compact _ _ _ _).mpr pm
    exact p.incidence.rays.single
      ((measure_balance p h.anchor (g xx) ee xi xj den prod).mp m).1
      ((measure_balance p h.anchor (g yy) ee yk yl den prod').mp m').1
  rintro rfl
  apply marks_equal h vA
  intro q t
  exact (measure_balance p h.anchor (g xx) ee xi xj den prod).trans
    (measure_balance p h.anchor (g yy) ee yk yl den prod').symm

theorem marks_coefficients (ax : Adjoint Q e f x u) (ay : Adjoint Q e f y v)
    (xu : Times Q e f x u a) (yv : Times Q e f y v a)
    (tr : Plus Q e f x u b) (tr' : Plus Q e f y v c) :
    (∃ z, A x e z ∧ A y e z) ↔ b=c := by
  have p := h.spine
  obtain ⟨_,_,_,_,xi,xj,m,eb,t⟩ := marks_expand p ax xu tr
  obtain ⟨_,_,_,_,yk,yl,n,ec,s⟩ := marks_expand p ay yv tr'
  have ops := Seed.moves p.incidence p.moves
  refine (marks_target h vA (line_pair p ax.radial ax xu) (line_pair p ay.radial ay yv)
    xi xj yk yl m n).trans ?_
  constructor
  · rintro rfl
    have eq := ops.cancel p.origin (ops.commute p.origin t) (ops.commute p.origin s)
    exact ops.cancel p.origin eb (eq.symm ▸ ec)
  rintro rfl
  have eq := ops.single p.origin eb ec
  exact ops.single p.origin t (eq.symm ▸ s)

theorem marks_iff (rx : Radial Q e x) (ry : Radial Q e y) :
    TwoMarks A e o x y ↔ SamePolynomial Q e f x y := by
  have p := h.spine
  constructor
  · rintro ⟨o',e'⟩
    obtain ⟨_,u⟩ := adjoint_exists p rx
    obtain ⟨_,v⟩ := adjoint_exists p ry
    obtain ⟨_,xu⟩ := p.product rx u.1
    obtain ⟨_,yv⟩ := p.product ry v.1
    obtain rfl := (marks_origin h vA (line_pair p rx u xu) (line_pair p ry v yv)).mp o'
    have ops := Seed.moves p.incidence p.moves
    obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx u.1
    obtain ⟨_,tr'⟩ := ops.sum_exists p.origin ry v.1
    obtain rfl := (marks_coefficients h vA u v xu yv tr tr').mp e'
    exact ⟨_,_,_,_,u,v,xu,yv,tr,tr'⟩
  rintro ⟨_,_,_,_,u,v,xu,yv,tr,tr'⟩
  exact ⟨(marks_origin h vA (line_pair p rx u xu) (line_pair p ry v yv)).mpr rfl,
    (marks_coefficients h vA u v xu yv tr tr').mpr rfl⟩

#print axioms TwoMarks
#print axioms SamePolynomial
#print axioms marks_expand
#print axioms marks_equal
#print axioms marks_origin
#print axioms marks_target
#print axioms marks_coefficients
#print axioms marks_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

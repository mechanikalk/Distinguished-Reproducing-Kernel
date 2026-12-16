import NativeTriangleComponents
import NativeTriangleFormula

/-! Rotate the third measurement to the unit while keeping the first fixed. This gives the two coordinate differences directly from either projection. -/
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


variable {q0 q1 q2 t0 t1 t2 : X}

theorem origin_transfer (h : FactorGeometry Q e f o)
    (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y a)
    (m : RowMeasure Q e f o o x q t) : RowMeasure Q e f o o y q t := by
  have p := h.spine
  obtain ⟨d,ed⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) xx.1
  have bal {w} (g : Projective.pairing Q e w w a) :=
    measure_balance p h.anchor (origin_form p o)
      (show Projective.form Q e true w w d from ⟨_,g,(p.incidence.projective_plus p.moves _ _ _).mpr ed⟩)
      (origin_form p w) (form_origin p w) (p.unit_left ed.1) (p.unit_left (.inl rfl)) (q:=q) (t:=t)
  exact (bal yy).mpr ((bal xx).mp m)

theorem second_formula (h : FactorGeometry Q e f o)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (ax : Adjoint Q e f x u) (xu : Times Q e f x u n) (xj : Times Q e f x j y)
    (r : HalfTrace Q e f y b) (m0 : RowMeasure Q e f o o x q0 t0)
    (m2 : RowMeasure Q e f o x i q2 t2) (half : Plus Q e f k k e) (mul : Times Q e f b t0 w) :
    ¬ Origin Q t0 ∧ Plus Q e f k w t2 ∧ Plus Q e f q2 w k := by
  have p := h.spine
  obtain ⟨_,iu⟩ := p.product ai.radial ax.1
  have ay := ax.product p (ai.reverse p) xj iu
  have yv := third_product p ij xu xj iu
  have origin := origin_transfer h (line_pair p ax.radial ax xu) (line_pair p ay.radial ay yv) m0
  have shifted := (third_metric p ai ij ax xu xj iu true _ _).mp ((h.arithmetic.compact _ _ _ _).mp m2)
  exact ordered_formula h ay yv r origin ((h.arithmetic.compact _ _ _ _).mpr shifted) half mul

theorem cartesian_formula (h : FactorGeometry Q e f o) (c : Abelian Q e f)
    (phase : AxialPhase Q e f o i) (d : Cartesian Q e f i x a b)
    (m0 : RowMeasure Q e f o o x q0 t0) (m1 : RowMeasure Q e f o x e q1 t1)
    (m2 : RowMeasure Q e f o x i q2 t2) (half : Plus Q e f k k e) :
    ¬ Origin Q t0 ∧ ∃ v w, Times Q e f a t0 v ∧ Times Q e f b t0 w ∧
      Plus Q e f k v t1 ∧ Plus Q e f k w t2 ∧ Plus Q e f q1 v k ∧ Plus Q e f q2 w k := by
  have p := h.spine
  obtain ⟨_,ai,ij,zero⟩ := phase
  obtain ⟨_,ax⟩ := adjoint_exists p d.radial
  obtain ⟨_,xu⟩ := p.product d.radial ax.1
  obtain ⟨_,xj⟩ := p.product d.radial ai.1
  obtain ⟨r,s⟩ := (Cartesian.components p c ai ij zero xj).mp d
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,add⟩ := (h.arithmetic.compact _ _ _ _).mp m0
  obtain ⟨_,av⟩ := p.product d.realPart.1 add.1
  obtain ⟨_,bw⟩ := p.product d.imagPart.1 add.1
  obtain ⟨nt,l,m⟩ := ordered_formula h ax xu r m0 m1 half av
  obtain ⟨_,l',m'⟩ := second_formula h ai ij ax xu xj s m0 m2 half bw
  exact ⟨nt,_,_,av,bw,l,l',m,m'⟩

#print axioms origin_transfer
#print axioms second_formula
#print axioms cartesian_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

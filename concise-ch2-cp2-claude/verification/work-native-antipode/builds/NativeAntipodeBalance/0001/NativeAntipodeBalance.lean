import NativeAntipodeDifference

/-! Express the two readings using an ordered product equation. This keeps both denominator factors in their original order. -/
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

variable {d h : X}
variable (p : Spine Q e f o)
include p

theorem measure_balance (anc : Anchor Q e)
    (xx : Projective.form Q e true x x a) (yy : Projective.form Q e true y y b)
    (xy : Projective.form Q e true x y c) (yx : Projective.form Q e true y x d)
    (den : Times Q e f a b u) (cross : Times Q e f c d v) :
    RowMeasure Q e f o x y q t ↔ Times Q e f t u v ∧ PointShift Q o t q e := by
  have row := row_factor p anc
  have same {r s l k : X} (j : RowFactor Q e f o r s l) (m : Projective.form Q e true r s k) :
      l=k := by
    obtain ⟨_,_,_,unique⟩ := form_value p true r s
    exact (unique _ ((row _ _ _).mp j)).trans (unique _ m).symm
  constructor
  · rintro ⟨_,_,_,_,_,_,s,l,i,j,w,_,g,k,hq⟩
    obtain rfl := same s xx
    obtain rfl := same l yy
    obtain rfl := same i xy
    obtain rfl := same j yx
    have hit := p.incidence.rays.single
      (scaled_value p (product_axes den).2 ((point_scale p _ _ _).mp w)) den
    have val := p.incidence.rays.single
      (scaled_value p (product_axes cross).2 ((point_scale p _ _ _).mp g)) cross
    exact ⟨scaled_value p (product_axis den) ((point_scale p _ _ _).mp (hit ▸ val ▸ k)),hq⟩
  rintro ⟨k,hq⟩
  exact ⟨_,_,_,_,_,_,(row _ _ _).mpr xx,(row _ _ _).mpr yy,(row _ _ _).mpr xy,
    (row _ _ _).mpr yx,((motion_product p _ _ _).mpr den).2,
    p.product_nonzero (compact_live p anc xx) (compact_live p anc yy) den,
    ((motion_product p _ _ _).mpr cross).2,((motion_product p _ _ _).mpr k).2,hq⟩

theorem scaled_norm (ha : Adjoint Q e f h h) (sc : ProjectiveScale Q e h z w)
    (zz : Projective.pairing Q e z z a) (ww : Projective.pairing Q e w w b)
    (ha' : Times Q e f h a c) : Times Q e f c h b := by
  have zw := scale_pairing_left p sc zz ha'
  obtain ⟨_,ac⟩ := p.product zz.1 ha.1
  obtain ⟨_,_,wz,_⟩ := pair_value p z w
  have adj := ha.product p (pair_hermitian p zz zz) ha' ac
  obtain rfl := adjoint_unique p (pair_hermitian p zw wz) adj
  obtain ⟨_,v⟩ := p.product ha.1 wz.1
  have eq := pair_unique p (scale_pairing_left p sc wz v) ww
  exact p.associate ha' ac (eq ▸ v)

#print axioms measure_balance
#print axioms scaled_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

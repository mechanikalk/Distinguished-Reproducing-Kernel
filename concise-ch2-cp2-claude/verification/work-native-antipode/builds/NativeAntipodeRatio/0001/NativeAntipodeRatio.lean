import NativeAntipodeSquare
import NativeAntipodeMotion

/-! Transfer a noncontact antipodal measurement to the row at the origin without changing either label. -/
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

theorem antipode_labels (h : FactorGeometry Q e f o) (neg : HalfTurn Q x y)
    (away : ¬ Q x y) (measure : RowMeasure Q e f o x y q t) :
    ∃ z, RowMeasure Q e f o o z q t := by
  have p := h.spine
  have m := Seed.moves p.incidence p.moves
  have s := (half_iff p x y).mp neg
  obtain ⟨n,r,xx,_⟩ := pair_value p x x
  have yy := (negate_pairing p s s n).mp xx
  obtain ⟨d,en⟩ := m.sum_exists p.origin (.inl rfl) r
  have dx : Projective.form Q e true x x d :=
    ⟨n,xx,(p.incidence.projective_plus p.moves _ _ _).mpr en⟩
  have dy : Projective.form Q e true y y d :=
    ⟨n,yy,(p.incidence.projective_plus p.moves _ _ _).mpr en⟩
  obtain ⟨k,ra,cross,_⟩ := form_value p true x y
  have back : Projective.form Q e true y x k := by
    obtain ⟨_,v,j⟩ := cross
    exact ⟨_,(negate_pairing p s (negate_reverse p s) _).mp v,j⟩
  have adj := form_hermitian p cross back
  have nh : ¬Origin Q k := fun z => away ((contact_level p h.anchor cross).mpr (p.pin z))
  have hn : Plus Q e f k n e := by
    obtain ⟨_,add⟩ := m.sum_exists p.origin ra r
    have form := form_translation p cross xx (negate_reverse p s) add
    obtain ⟨_,_,_,single⟩ := form_value p true x o
    exact (single _ form).trans (single _ (form_origin p x)).symm ▸ add
  obtain ⟨u,kk⟩ := p.product ra ra
  obtain ⟨v,dd⟩ := p.product en.1 en.1
  obtain ⟨tv,shift⟩ := (measure_balance p h.anchor dx dy cross back dd kk).mp measure
  obtain ⟨z,a,zz,au⟩ := antipode_scale p xx hn en adj nh kk dd
  have ta : Times Q e f t a e := by
    obtain ⟨_,ta⟩ := p.product (product_axes tv).1 (product_axes au).1
    exact p.cancel_right (p.product_nonzero nh nh kk)
      (p.associate ta au tv) (p.unit_left (product_axis kk)) ▸ ta
  exact ⟨z,(measure_balance p h.anchor (origin_form p o) zz (origin_form p z) (form_origin p z)
    (p.unit_left (product_axes au).1) (p.unit_left (.inl rfl))).mpr ⟨ta,shift⟩⟩

#print axioms antipode_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

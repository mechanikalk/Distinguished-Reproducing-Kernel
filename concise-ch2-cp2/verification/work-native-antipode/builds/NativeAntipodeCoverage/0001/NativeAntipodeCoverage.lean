import NativeAntipodeAllRows
import NativeAntipodeGap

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

/- If v + z = u with v nonzero and t u = v, the inverse of t
is the unit plus the represented scalar z v⁻¹. -/
theorem gap_ratio (p : Spine Q e f o) (m : NormsCentral Q e f)
    (sv : SquareValue Q e f v) (nv : ¬ Origin Q v)
    (sz : SquareValue Q e f z) (gap : Plus Q e f v z u) (tu : Times Q e f t u v) :
    ∃ w k, SquareValue Q e f w ∧ Plus Q e f e w k ∧ Times Q e f t k e := by
  have rv := product_axis tu
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr gap).2.1
  obtain ⟨_,ri,_,vi,iv,_⟩ := p.two_sided_inverse rv nv
  obtain ⟨_,zi⟩ := p.product rz ri
  have sw := square_product p m sz (square_inverse p m sv vi) zi
  obtain ⟨_,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (a:=e)
    (.inl rfl) (product_axis zi)
  obtain ⟨_,kv⟩ := p.product add.1 rv
  have eq := p.incidence.single p.moves
    (p.right_dist add (p.unit_left rv) (p.inverse_undo_right iv zi) kv) gap
  obtain ⟨_,tk⟩ := p.product (product_axes tu).1 add.1
  exact ⟨_,_,sw,add,p.cancel_right nv (p.associate tk (eq ▸ kv) tu) (p.unit_left rv) ▸ tk⟩

theorem measure_on_rows (h : FactorGeometry Q e f o) (m : NormsCentral Q e f)
    (nxy : ¬ Q x y) (val : RowMeasure Q e f o x y q t) (r : X) :
    ∃ s, RowMeasure Q e f o r s q t := by
  have p := h.spine
  obtain ⟨_,ra,xx,_⟩ := form_value p true x x
  obtain ⟨_,rb,yy,_⟩ := form_value p true y y
  obtain ⟨_,rc,xy,_⟩ := form_value p true x y
  obtain ⟨_,rd,yx,_⟩ := form_value p true y x
  obtain ⟨_,den⟩ := p.product ra rb
  obtain ⟨_,cross⟩ := p.product rc rd
  have nc := fun g => nxy ((contact_level p h.anchor xy).mpr (p.pin g))
  have nd := fun g => nxy (p.symmetric ((contact_level p h.anchor yx).mpr (p.pin g)))
  have nv := p.product_nonzero nc nd cross
  obtain ⟨_,sz,gap⟩ := represented_gap h m xx yy xy yx den cross
  obtain ⟨tu,shift⟩ := (measure_balance p h.anchor xx yy xy yx den cross).mp val
  obtain ⟨_,_,sw,add,tk⟩ := gap_ratio p m ⟨_,_,form_hermitian p xy yx,cross⟩ nv sz gap tu
  exact all_rows p h.anchor m sw add tk shift r

theorem label_on_rows (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (nxy : ¬ Q x y) (val : A x y z) (r : X) :
    ∃ s, A r s z := by
  rcases v with k|k
  · obtain ⟨_,g⟩ := (k x y z).mp val
    obtain ⟨_,w⟩ := measure_on_rows h m nxy g r
    exact ⟨_,(k _ _ _).mpr ⟨_,w⟩⟩
  obtain ⟨_,g⟩ := (k x y z).mp val
  obtain ⟨_,w⟩ := measure_on_rows h m nxy g r
  exact ⟨_,(k _ _ _).mpr ⟨_,w⟩⟩

theorem label_coverage (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (val : A x y z) : (∀ r, ∃ s, A r s z) ↔ ¬ Q x y := by
  refine ⟨?_,fun n => label_on_rows h v m n val⟩
  intro cover hit
  obtain ⟨s,k⟩ := cover o
  have u := measurement_values (A:=A) h (endpoint_contact h hit)
  rcases v with d|d
  · obtain rfl := (u.1 d _).mp val
    exact h.spine.origin s ((endpoint_quadrance h).mp ((d _ _ _).mp k))
  obtain rfl := (u.2 d _).mp val
  exact h.spine.origin s ((endpoint_spread h).mp ((d _ _ _).mp k))

#print axioms gap_ratio
#print axioms measure_on_rows
#print axioms label_on_rows
#print axioms label_coverage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

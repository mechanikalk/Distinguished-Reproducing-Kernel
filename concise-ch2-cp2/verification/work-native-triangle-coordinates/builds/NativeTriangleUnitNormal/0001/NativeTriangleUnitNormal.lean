import NativeAxialSelectionDual

/-! Comparing a single axial point with the unit in both orders tests
commutation with its adjoint. The two denominators agree because the
diagonal form at the unit is the sum of two units. -/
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

def UnitReciprocity (A : X → X → X → Prop) (Q : X → X → Prop) (e : X) :=
  ∀ {x z}, Radial Q e x → A x e z → A e x z

theorem unit_normal_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (adj : Adjoint Q e f x y) :
    (∃ z, A x e z ∧ A e x z) ↔ CommutesAt Q e f x y := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,two⟩ := ops.sum_exists p.origin re re
  have ee : Projective.form Q e true e e a := ⟨_,p.unit_pair re,(add _ _ _).mpr two⟩
  obtain ⟨_,r,xx,_⟩ := form_value p true x x
  have unit {u} (ru : Radial Q e u) : CommutesAt Q e f u e :=
    ⟨_,p.unit_right ru,p.unit_left ru⟩
  obtain ⟨_,den,den'⟩ := skew_sum p two (unit r) (unit r)
  obtain ⟨i,ex⟩ := ops.sum_exists p.origin re adj.radial
  obtain ⟨j,ey⟩ := ops.sum_exists p.origin re adj.1
  have xe : Projective.form Q e true x e i := ⟨_,p.unit_pair adj.radial,(add _ _ _).mpr ex⟩
  have ey' : Projective.form Q e true e x j :=
    ⟨_,line_pair p re adj (p.unit_left adj.1),(add _ _ _).mpr ey⟩
  obtain ⟨_,ij⟩ := p.product ex.1 ey.1
  obtain ⟨_,ji⟩ := p.product ey.1 ex.1
  constructor
  · rintro ⟨_,v,w⟩
    obtain ⟨_,_,m,_⟩ := h.arithmetic.values x e
    obtain ⟨_,pm⟩ := shared_ratio h vA m v w
    have m' := (h.arithmetic.compact _ _ _ _).mpr pm
    obtain rfl := p.incidence.rays.single
      ((measure_balance p h.anchor xx ee xe ey' den ij).mp m).1
      ((measure_balance p h.anchor ee xx ey' xe den' ji).mp m').1
    obtain ⟨_,iy,yi⟩ := commute_remainder p ey (unit ex.1) ⟨_,ij,ji⟩
    obtain ⟨_,yx,xy⟩ := commute_remainder p ex (unit adj.1) ⟨_,yi,iy⟩
    exact ⟨_,xy,yx⟩
  rintro ⟨_,xy,yx⟩
  obtain ⟨_,yi,iy⟩ := skew_sum p ex (unit adj.1) ⟨_,yx,xy⟩
  obtain ⟨_,m,n⟩ := skew_sum p ey (unit ex.1) ⟨_,iy,yi⟩
  apply marks_equal h vA
  intro q t
  exact (measure_balance p h.anchor xx ee xe ey' den m).trans
    (measure_balance p h.anchor ee xx ey' xe den' n).symm

#print axioms UnitReciprocity
#print axioms unit_normal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

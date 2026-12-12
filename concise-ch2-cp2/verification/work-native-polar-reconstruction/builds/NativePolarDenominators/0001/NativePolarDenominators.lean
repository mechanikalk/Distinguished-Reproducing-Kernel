import NativePolarFinite

/-! Remove inverse tests from finite drawings. Radial projection to the
unit strip supplies denominator intersections. Cancellation propagates
conjugate pairs backwards through a product with nonzero output. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Grid Radial Times Conjugate Numeral Inverse)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

structure GeometricDrawings (Q : X → X → Prop) (e f i : X) : Prop extends DrawingRules Q e f i where
  unit : ¬ Origin Q e
  positive : ∀ n x, Numeral Q e f (n+1) x → ¬ Origin Q x
  vertical : ∀ x z, Drawn Q e f i x → Grid Q e f x e z → Radial Q f z → Origin Q x
  project : ∀ z, ¬ Radial Q f z → ∃ u y, Grid Q e f e y u ∧ Radial Q u z
  cancel : ∀ x u z w y, DrawPair Q e f i x u → DrawPair Q e f i z w →
    ¬ Origin Q z → Times Q e f x y z → ¬ Origin Q u ∧
      ∀ v, Times Q e f u v w → Conjugate Q e f y v

namespace GeometricDrawings
variable (h : GeometricDrawings Q e f i)

private theorem numeral_drawn {n : Nat} {x : X} (hx : Numeral Q e f n x) :
    Drawn Q e f i x := by
  induction n generalizing x with
  | zero => exact ⟨.zero,hx⟩
  | succ n ih =>
    obtain ⟨y,hy,p⟩ := hx
    obtain ⟨t,ht⟩ := ih hy
    exact ⟨.add t .one,y,ht,e,rfl,p⟩

include h

theorem numeral (n : Nat) : ∃ x, Numeral Q e f n x := by
  induction n with
  | zero => exact h.base
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := h.sum x e (numeral_drawn hx) ⟨.one,rfl⟩
    exact ⟨y,x,hx,hy⟩

theorem invert {x : X} (hx : Drawn Q e f i x) (hn : ¬ Origin Q x) :
    ∃ y, Inverse Q e f x y := by
  obtain ⟨_,_,z,_,hg,_⟩ := h.sum x e hx ⟨.one,rfl⟩
  obtain ⟨u,y,hu,hr⟩ := h.project z (fun hz => hn (h.vertical x z hx hg hz))
  exact ⟨y,z,u,hg,hu,hr⟩

theorem finite : FiniteDrawings Q e f i := by
  refine ⟨h.toDrawingRules,?_,?_⟩
  · intro n
    obtain ⟨x,hx⟩ := h.numeral (n+1)
    obtain ⟨y,hy⟩ := h.invert (numeral_drawn hx) (h.positive n x hx)
    exact ⟨x,y,hx,hy⟩
  · intro x u y hx hy
    have he : DrawPair Q e f i e e := ⟨⟨.one,rfl⟩,⟨.one,rfl⟩,h.fixOne⟩
    obtain ⟨hn,hv⟩ := h.cancel _ _ _ _ y hx he h.unit hy
    obtain ⟨v,ht⟩ := h.invert hx.2.1 hn
    exact ⟨v,ht,hv v ht⟩

end GeometricDrawings

open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag)

theorem chart_geometric (C : ChartMap Q) :
    GeometricDrawings Q C.E C.F (C.axisPoint imag) := by
  refine ⟨(chart_finite C).toDrawingRules,?_,?_,?_,?_,?_⟩
  · exact fun h => zero_ne_one ((C.axis_eq 0 1).mp ((C.origin C.E).mp h).symm)
  · intro n x hx ho
    have hn := (C.axis_eq _ _).mp (((C.numeral _ _).mp hx).symm.trans ((C.origin _).mp ho))
    exact NativeCauchyScalars.cast_nat_ne_zero (Nat.succ_ne_zero n) hn
  · intro x z hx hg hr
    obtain ⟨a,rfl⟩ := chart_drawn C (C.on_axis _) hx
    obtain rfl := (C.grid a 1 _).mp hg
    have he := (C.radial 0 1 a 1).mp hr
    exact (C.origin _).mpr ((C.axis_eq _ _).mpr (by grind only))
  · intro z hz
    obtain ⟨a,b,rfl⟩ := C.exists_xy z
    have ha : a≠0 := fun he => hz ((C.radial 0 1 a b).mpr (by grind only))
    have hi : a⁻¹*a=1 := NativeCauchyScalarInverse.inverse_mul_cancel _ ha
    exact ⟨_,_,(C.grid 1 (b*a⁻¹) _).mpr rfl,(C.radial _ _ _ _).mpr (by grind only)⟩
  · intro x u z w y hx hz hn ht
    obtain ⟨a,rfl,rfl⟩ := chart_drawPair C hx
    obtain ⟨c,rfl,rfl⟩ := chart_drawPair C hz
    obtain ⟨b,rfl⟩ := (C.axis _).mp ht.2.choose_spec.choose_spec.2.1.2.1
    have hc := (C.axis_eq _ _).mp ((C.times _ _ _).mp ht)
    have hn' : c≠0 := fun he => hn ((C.origin _).mpr ((C.axis_eq _ _).mpr he))
    have ha : star a≠0 := by
      intro he
      have h0 := (star_involutive a).symm.trans ((congrArg star he).trans star_zero)
      exact hn' (by grind only)
    refine ⟨fun ho => ha ((C.axis_eq _ _).mp ((C.origin _).mp ho)),?_⟩
    intro v hv
    obtain ⟨d,rfl⟩ := (C.axis _).mp hv.2.choose_spec.choose_spec.2.1.2.1
    have hd := (C.axis_eq _ _).mp ((C.times _ _ _).mp hv)
    rw [hc,star_mul] at hd
    have hh := ((mul_eq_zero_iff (star a) (d-star b)).mp (by grind only)).resolve_left ha
    exact (C.conjugate _ _).mpr ((C.axis_eq _ _).mpr (by grind only))

#print axioms GeometricDrawings
#print axioms GeometricDrawings.invert
#print axioms GeometricDrawings.finite
#print axioms chart_geometric
end Concise.NativeIncidenceDiagram

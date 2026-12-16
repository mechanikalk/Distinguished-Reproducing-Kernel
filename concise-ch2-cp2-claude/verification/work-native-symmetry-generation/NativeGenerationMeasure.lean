import NativeGenerationCalibration

/-! Measure by a projective proportion. Use both orders of a pair
and a single dilation taking the diagonal product to the crossed
product. No conjugation, division or inverse occurs in the test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

open Projective (form times plus)
variable (p : ReciprocalPanel Q e f i)

def Measure (Q : X → X → Prop) (e : X) (s : Bool) (x y q t : X) :=
  ∃ u v d a b c, form Q e s x x u ∧ form Q e s y y v ∧
    times Q e u v d ∧ ¬ Origin Q d ∧
    form Q e s x y a ∧ form Q e s y x b ∧ times Q e a b c ∧
    times Q e t d c ∧ plus Q e t q e

def Distance (Q : X → X → Prop) (e : X) (s : Bool) (x y q : X) :=
  ∃ t, Measure Q e s x y q t

def Angle (Q : X → X → Prop) (e : X) (s : Bool) (x y t : X) :=
  ∃ q, Measure Q e s x y q t

include p
theorem measure_iff (s : Bool) (x y q t : X) :
    Measure Q e s x y q t ↔ metric Q e s x y q t := by
  obtain ⟨hb,m,g,h⟩ := p.toPanel
  apply Iff.trans _ (p.metric_iff s x y q t).symm
  constructor
  · rintro ⟨u,v,d,a,b,c,xx,yy,uv,nd,xy,yx,ab,td,add⟩
    have left := (p.form_iff _ _ _ _).mp xy
    obtain ⟨_,ca⟩ := m.conjugate_exists g ab.1
    have rev := p.signed_hermitian left ca
    obtain rfl := m.form_unique g h rev ((p.form_iff _ _ _ _).mp yx)
    obtain ⟨_,rr,_,dr,_⟩ := m.right_inverse g h uv.2.2.1 nd
    obtain ⟨_,cr⟩ := m.product_exists g h ab.2.2.1 rr
    have out := m.mul_assoc g h hb ((p.times_iff _ _ _).mp td) dr cr (m.times_one g td.1)
    exact ⟨d,⟨_,(p.form_iff _ _ _ _).mp xx,_,(p.form_iff _ _ _ _).mp yy,
      (p.times_iff _ _ _).mp uv⟩,_,dr,_,left,_,ca,_,(p.times_iff _ _ _).mp ab,
      out ▸ cr,(p.plus_iff _ _ _).mp add⟩
  · rintro ⟨d,⟨u,xx,v,yy,uv⟩,r,dr,a,xy,b,ca,c,ab,cr,add⟩
    have nd := (m.factors_nonzero g h dr p.incidence.unit).1
    have rt := product_axis cr
    obtain ⟨_,td⟩ := m.product_exists g h rt (product_axis uv)
    obtain ⟨_,mul⟩ := m.product_exists g h (product_axis td) ((p.times_iff _ _ _).mpr dr).2.1
    have assoc := m.mul_assoc g h hb td dr mul (m.times_one g rt)
    have nr := (m.factors_nonzero g h dr p.incidence.unit).2
    have eq := m.right_cancel g h hb nr (assoc ▸ mul) cr
    exact ⟨u,v,d,a,b,c,(p.form_iff _ _ _ _).mpr xx,(p.form_iff _ _ _ _).mpr yy,
      (p.times_iff _ _ _).mpr uv,nd,(p.form_iff _ _ _ _).mpr xy,
      (p.form_iff _ _ _ _).mpr (p.signed_hermitian xy ca),(p.times_iff _ _ _).mpr ab,
      (p.times_iff _ _ _).mpr (eq ▸ td),(p.plus_iff _ _ _).mpr add⟩

theorem distance_iff (s : Bool) : Agree (Distance Q e s) (quadrance Q e s) :=
  fun _ _ _ => exists_congr fun _ => measure_iff p s _ _ _ _

theorem angle_iff (s : Bool) : Agree (Angle Q e s) (spread Q e s) :=
  fun _ _ _ => exists_congr fun _ => measure_iff p s _ _ _ _

#print axioms Measure
#print axioms measure_iff
#print axioms distance_iff
#print axioms angle_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

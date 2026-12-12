import NativePolarProduct
import NativePolarBounded

/-! Compare finite drawings and sequences without passing to the
quotient of Cauchy sequences. For finite readings of the same code,
an alternating sequence is already a constant sequence of codes. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Plus Times Conjugate Opposite)
open NativeCauchyScalars (Sequence sequenceConstant sequenceMul sequenceAdd sequenceStar)
open NativeGaussianRational (Scalar)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {a b : Sequence}

/-- An actual sequence of finite readings with a tested limit. -/
def Tracks (Q : X → X → Prop) (e f i : X) (a : Sequence) (x : X) :=
  ∃ u, Stream Q e f i a u ∧ Tends Q e f i u x

theorem Written.tracks {c : Scalar} (hc : Written Q e f i c x) :
    Tracks Q e f i (sequenceConstant c) x :=
  ⟨fun _ => x,fun _ => hc,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩

theorem reached_tracks : Reached Q e f i x ↔ ∃ a, Tracks Q e f i a x := by
  constructor
  · rintro ⟨u,d,h⟩
    obtain ⟨a,t⟩ := drawings_iff.mp d
    exact ⟨a,u,t,h⟩
  · rintro ⟨a,u,t,h⟩
    exact ⟨u,drawings_iff.mpr ⟨a,t⟩,h⟩

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem rapid : RapidTests Q e f i := (h.point.code_arithmetic.drawing_tests h.point.limits).1

theorem separated : Separates Q e f i := h.rapid.separates h.point.finite h.point.grid

theorem finishes : Finishes Q e f i := h.rapid.finishes h.separated

theorem finite_unique {c : Scalar} (hx : Written Q e f i c x) (hy : Written Q e f i c y) :
    x=y := by
  let u (n : Nat) := if n%2=0 then x else y
  have w : Stream Q e f i (sequenceConstant c) u := by
    intro n
    unfold u
    split
    · exact hx
    · exact hy
  obtain ⟨z,hz⟩ := h.finishes (drawings_iff.mpr ⟨_,w⟩)
  have fixed {a : X} (t : Written Q e f i c a) (φ : Nat → Nat) (late : ∀ n, n≤φ n)
      (eq : ∀ n, u (φ n)=a) : a=z := by
    have d : DrawsTo Q e f i (fun _ => a) a :=
      ⟨drawings_iff.mpr ⟨sequenceConstant c,fun _ => t⟩,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩
    have test := hz.skip φ late
    rw [show (fun n => u (φ n))=(fun _ => a) from funext eq] at test
    exact h.separated d test
  have he := fixed hx (fun n => 2*n) (by intro n; dsimp; omega)
    (by intro n; unfold u; rw [if_pos (by dsimp; omega)])
  have ho := fixed hy (fun n => 2*n+1) (by intro n; dsimp; omega)
    (by intro n; unfold u; rw [if_neg (by dsimp; omega)])
  exact he.trans ho.symm

theorem imag_square : ∃ j, Opposite Q e f e j ∧ Times Q e f i i j := by
  obtain ⟨j,hj⟩ := h.point.finite.times Written.imag Written.imag
  have hm : Written Q e f i (-1 : Scalar) j := by
    rw [← show NativeGaussianRational.imag*NativeGaussianRational.imag= -1 from
      NativeGaussianRational.imag_square]
    exact Written.imag.mul Written.imag hj
  obtain ⟨z,hz⟩ := h.point.finite.plus Written.one hm
  obtain ⟨o,ho⟩ := h.point.finite.origin
  have zero : Written Q e f i 0 z := by
    rw [show (0 : Scalar)=1+ -1 by grind only]
    exact Written.one.add hm hz
  exact ⟨j,⟨z,(h.finite_unique (Written.zero ho) zero) ▸ ho,hz⟩,hj⟩

theorem finite_drawings : FiniteDrawings Q e f i := by
  have d := h.point.finite
  refine ⟨⟨d.origin,h.imag_square,d.sum,d.product,d.fixZero,d.fixOne,d.reverseImag,
    d.liftNeg,d.liftAdd,d.liftMul⟩,?_,d.liftInv⟩
  intro n
  obtain ⟨x,hx⟩ := d.numeral (n+1)
  obtain ⟨y,hy⟩ := d.invert (written_numeral hx).drawn (h.point.integers.apart _ _ hx)
  exact ⟨x,y,hx,hy⟩

theorem write (c : Scalar) : ∃ x, Written Q e f i c x := by
  have d := h.finite_drawings
  obtain ⟨x,hx⟩ := d.rational c.re
  obtain ⟨y,hy⟩ := d.rational c.im
  obtain ⟨u,hu⟩ := d.times Written.imag hy
  have hv := Written.imag.mul hy hu
  obtain ⟨z,hz⟩ := d.plus hx hv
  have eq : NativeGaussianRational.ofRat c.re +
      NativeGaussianRational.imag * NativeGaussianRational.ofRat c.im = c := by
    apply NativeGaussianRational.Scalar.ext
    · change c.re + (0*c.im - 1*0) = c.re
      grind only
    · change 0 + (0*0 + 1*c.im) = c.im
      grind only
  exact ⟨z,eq ▸ hx.add hv hz⟩

theorem track_unique (hx : Tracks Q e f i a x) (hy : Tracks Q e f i b y)
    (eq : ∀ n, a.values n=b.values n) : x=y := by
  obtain ⟨u,hu,lu⟩ := hx
  obtain ⟨v,hv,lv⟩ := hy
  have uv : u=v := funext fun n => h.finite_unique (hu n) ((eq n).symm ▸ hv n)
  exact h.separated ⟨drawings_iff.mpr ⟨_,hu⟩,lu⟩ (uv.symm ▸ lv)

theorem track_total (a : Sequence) : ∃ x, Tracks Q e f i a x := by
  let u n := Classical.choose (h.write (a.values n))
  have hu : Stream Q e f i a u := fun n => Classical.choose_spec (h.write _)
  obtain ⟨x,hx⟩ := h.finishes (drawings_iff.mpr ⟨a,hu⟩)
  exact ⟨x,u,hu,hx⟩

theorem track_mul (hx : Tracks Q e f i a x) (hy : Tracks Q e f i b y) :
    ∃ z, Tracks Q e f i (sequenceMul a b) z ∧ Times Q e f x y z := by
  obtain ⟨u,hu,lu⟩ := hx
  obtain ⟨v,hv,lv⟩ := hy
  let w n := Classical.choose (h.point.finite.times (hu n) (hv n))
  have ht n : Times Q e f (u n) (v n) (w n) :=
    Classical.choose_spec (h.point.finite.times (hu n) (hv n))
  have hw : Stream Q e f i (sequenceMul a b) w := fun n => (hu n).mul (hv n) (ht n)
  have d := drawings_iff.mpr ⟨_,hw⟩
  obtain ⟨z,hz⟩ := h.finishes d
  exact ⟨z,⟨w,hw,hz⟩,RapidGraph.preserved h.rapid.times ⟨drawings_iff.mpr ⟨_,hu⟩,lu⟩
    ⟨drawings_iff.mpr ⟨_,hv⟩,lv⟩ ⟨d,hz⟩ ht⟩

theorem track_add (hx : Tracks Q e f i a x) (hy : Tracks Q e f i b y) :
    ∃ z, Tracks Q e f i (sequenceAdd a b) z ∧ Plus Q e f x y z := by
  obtain ⟨u,hu,lu⟩ := hx
  obtain ⟨v,hv,lv⟩ := hy
  let w n := Classical.choose (h.point.finite.plus (hu n) (hv n))
  have ht n : Plus Q e f (u n) (v n) (w n) :=
    Classical.choose_spec (h.point.finite.plus (hu n) (hv n))
  have hw : Stream Q e f i (sequenceAdd a b) w := fun n => (hu n).add (hv n) (ht n)
  have d := drawings_iff.mpr ⟨_,hw⟩
  obtain ⟨z,hz⟩ := h.finishes d
  exact ⟨z,⟨w,hw,hz⟩,RapidGraph.preserved h.rapid.plus ⟨drawings_iff.mpr ⟨_,hu⟩,lu⟩
    ⟨drawings_iff.mpr ⟨_,hv⟩,lv⟩ ⟨d,hz⟩ ht⟩

theorem track_star (hx : Tracks Q e f i a x) :
    ∃ y, Tracks Q e f i (sequenceStar a) y ∧ Conjugate Q e f x y := by
  obtain ⟨u,hu,lu⟩ := hx
  let v n := Classical.choose (h.point.finite.conjugate (hu n))
  have hv : Stream Q e f i (sequenceStar a) v :=
    fun n => (Classical.choose_spec (h.point.finite.conjugate (hu n))).1
  have ht n : Conjugate Q e f (u n) (v n) :=
    (Classical.choose_spec (h.point.finite.conjugate (hu n))).2
  have d := drawings_iff.mpr ⟨_,hv⟩
  obtain ⟨y,hy⟩ := h.finishes d
  exact ⟨y,⟨v,hv,hy⟩,h.rapid.star ⟨drawings_iff.mpr ⟨_,hu⟩,lu⟩ ⟨d,hy⟩ ht⟩

#print axioms finite_unique
#print axioms finite_drawings
#print axioms track_total
#print axioms track_star
#print axioms track_mul
end LocalBook.Three
end Concise.NativeIncidenceDiagram

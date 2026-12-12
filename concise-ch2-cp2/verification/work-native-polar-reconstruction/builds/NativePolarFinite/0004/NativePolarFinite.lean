import NativePolarTerms

/-! Finite tests use the incidence graphs and the raw drawing syntax.
Only positive numeral denominators require an inverse construction.
Conjugation extends from the marks along available constructions. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Plus Times Opposite Inverse Conjugate Numeral Radial)
open NativeGaussianRational (Scalar star)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {a b : Scalar}

def Drawn (Q : X → X → Prop) (e f i x : X) :=
  ∃ t, GaussianTerm.Draw Q e f i t x

def DrawPair (Q : X → X → Prop) (e f i x u : X) :=
  Drawn Q e f i x ∧ Drawn Q e f i u ∧ Conjugate Q e f x u

def UnaryLift (Q : X → X → Prop) (e f i : X) (op : X → X → Prop) :=
  ∀ x u z, DrawPair Q e f i x u → op x z → ∃ w, op u w ∧ Conjugate Q e f z w

def BinaryLift (Q : X → X → Prop) (e f i : X) (op : X → X → X → Prop) :=
  ∀ x u y v z, DrawPair Q e f i x u → DrawPair Q e f i y v → op x y z →
    ∃ w, op u v w ∧ Conjugate Q e f z w

structure DrawingRules (Q : X → X → Prop) (e f i : X) : Prop where
  origin : ∃ o, Origin Q o
  square : ∃ j, Opposite Q e f e j ∧ Times Q e f i i j
  sum : ∀ x y, Drawn Q e f i x → Drawn Q e f i y → ∃ z, Plus Q e f x y z
  product : ∀ x y, Drawn Q e f i x → Drawn Q e f i y → ∃ z, Times Q e f x y z
  fixZero : ∀ o, Origin Q o → Conjugate Q e f o o
  fixOne : Conjugate Q e f e e
  reverseImag : ∃ j, Opposite Q e f i j ∧ Conjugate Q e f i j
  liftNeg : UnaryLift Q e f i (Opposite Q e f)
  liftAdd : BinaryLift Q e f i (Plus Q e f)
  liftMul : BinaryLift Q e f i (Times Q e f)

structure FiniteDrawings (Q : X → X → Prop) (e f i : X) : Prop extends DrawingRules Q e f i where
  denominator : ∀ n : Nat, ∃ x y, Numeral Q e f (n+1) x ∧ Inverse Q e f x y
  liftInv : UnaryLift Q e f i (Inverse Q e f)

theorem Written.drawn (h : Written Q e f i a x) : Drawn Q e f i x := by
  obtain ⟨t,_,ht⟩ := h
  exact ⟨t,ht⟩

theorem written_numeral {n : Nat} (h : Numeral Q e f n x) : Written Q e f i (n : Scalar) x := by
  induction n generalizing x with
  | zero => exact Written.zero h
  | succ n ih =>
    obtain ⟨y,hy,p⟩ := h
    change Written Q e f i (NativeGaussianRational.natValue (n+1)) x
    rw [NativeGaussianRational.natValue_succ]
    exact (ih hy).add Written.one p

namespace FiniteDrawings
variable (h : FiniteDrawings Q e f i)
include h

theorem origin : ∃ o, Origin Q o := h.toDrawingRules.origin

theorem plus (hx : Written Q e f i a x) (hy : Written Q e f i b y) :
    ∃ z, Plus Q e f x y z := h.sum _ _ hx.drawn hy.drawn

theorem times (hx : Written Q e f i a x) (hy : Written Q e f i b y) :
    ∃ z, Times Q e f x y z := h.product _ _ hx.drawn hy.drawn

theorem natural (n : Nat) : ∃ x, Written Q e f i (n : Scalar) x := by
  cases n with
  | zero =>
    obtain ⟨o,ho⟩ := h.origin
    exact ⟨_,Written.zero ho⟩
  | succ n =>
    obtain ⟨x,_,hx,_⟩ := h.denominator n
    exact ⟨x,written_numeral hx⟩

theorem integer (n : Int) : ∃ x, Written Q e f i (n : Scalar) x := by
  cases n with
  | ofNat n => exact h.natural n
  | negSucc n =>
    obtain ⟨x,hx⟩ := h.natural (n+1)
    obtain ⟨m,hm,_⟩ := h.square
    have hu : Written Q e f i (-(1 : Scalar)) m := Written.one.neg hm
    obtain ⟨z,hz⟩ := h.times hu hx
    change ∃ x, Written Q e f i (NativeGaussianRational.intValue (-(Int.ofNat (n+1)))) x
    rw [NativeGaussianRational.intValue_neg]
    have he : (-1 : Scalar)*((n+1 : Nat) : Scalar)= -((n+1 : Nat) : Scalar) := by grind only
    change ∃ x, Written Q e f i (-((n+1 : Nat) : Scalar)) x
    exact ⟨z,he ▸ hu.mul hx hz⟩

theorem reciprocal {n : Nat} (hn : n≠0) :
    ∃ x, Written Q e f i (n : Scalar)⁻¹ x := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    obtain ⟨x,y,hx,hy⟩ := h.denominator n
    exact ⟨y,(written_numeral hx).inv (NativeGaussianRational.cast_nat_ne_zero hn) hy⟩

theorem rational (q : Rat) : ∃ x, Written Q e f i (NativeGaussianRational.ofRat q) x := by
  obtain ⟨x,hx⟩ := h.integer q.num
  obtain ⟨y,hy⟩ := h.reciprocal q.den_nz
  obtain ⟨z,hz⟩ := h.times hx hy
  have he := congrArg NativeGaussianRational.ofRat
    (NativeGaussianFractionPresentation.numerator_denominator q)
  rw [NativeGaussianFractionPresentation.ofRat_mul,NativeGaussianFractionPresentation.ofRat_inv] at he
  exact ⟨z,he ▸ hx.mul hy hz⟩

theorem total (a : Scalar) : ∃ x, Written Q e f i a x := by
  obtain ⟨x,hx⟩ := h.rational a.re
  obtain ⟨y,hy⟩ := h.rational a.im
  obtain ⟨u,hu⟩ := h.times Written.imag hy
  have hv := Written.imag.mul hy hu
  obtain ⟨z,hz⟩ := h.plus hx hv
  have he := NativeGaussianFractionPresentation.evaluate_quote a
  simp only [NativeGaussianFractionPresentation.quote,NativeGaussianFractionPresentation.evaluate,
    NativeGaussianFractionPresentation.evaluate_rationalExpression,
    NativeGaussianFractionPresentation.embed_imag] at he
  exact ⟨z,he ▸ hx.add hv hz⟩

theorem conjugate (hx : Written Q e f i a x) :
    ∃ y, Written Q e f i (star a) y ∧ Conjugate Q e f x y := by
  obtain ⟨t,ht,hd⟩ := hx
  induction ht generalizing x with
  | zero =>
    change Origin Q x at hd
    rw [show star (0 : Scalar)=0 from NativeGaussianRational.star_zero]
    exact ⟨x,Written.zero hd,h.fixZero x hd⟩
  | one =>
    change x=e at hd
    rw [show star (1 : Scalar)=1 from NativeGaussianRational.star_one,hd]
    exact ⟨_,Written.one,h.fixOne⟩
  | imag =>
    change x=i at hd
    obtain ⟨j,hj,hc⟩ := h.reverseImag
    rw [NativeGaussianRational.star_imag,hd]
    exact ⟨j,Written.imag.neg hj,hc⟩
  | @neg u a _ ih =>
    obtain ⟨y,hy,hp⟩ := hd
    obtain ⟨v,hv,hc⟩ := ih hy
    obtain ⟨w,hw,hh⟩ := h.liftNeg _ _ _ ⟨⟨u,hy⟩,hv.drawn,hc⟩ hp
    rw [show star (-a)= -star a from NativeGaussianRational.star_neg a]
    exact ⟨w,hv.neg hw,hh⟩
  | @add u v a b _ _ ih jh =>
    obtain ⟨y,hy,z,hz,hp⟩ := hd
    obtain ⟨r,hr,hc⟩ := ih hy
    obtain ⟨s,hs,hk⟩ := jh hz
    obtain ⟨w,hw,hh⟩ := h.liftAdd _ _ _ _ _ ⟨⟨u,hy⟩,hr.drawn,hc⟩ ⟨⟨v,hz⟩,hs.drawn,hk⟩ hp
    rw [show star (a+b)=star a+star b from NativeGaussianRational.star_add a b]
    exact ⟨w,hr.add hs hw,hh⟩
  | @mul u v a b _ _ ih jh =>
    obtain ⟨y,hy,z,hz,hp⟩ := hd
    obtain ⟨r,hr,hc⟩ := ih hy
    obtain ⟨s,hs,hk⟩ := jh hz
    obtain ⟨w,hw,hh⟩ := h.liftMul _ _ _ _ _ ⟨⟨u,hy⟩,hr.drawn,hc⟩ ⟨⟨v,hz⟩,hs.drawn,hk⟩ hp
    rw [show star (a*b)=star a*star b from NativeGaussianRational.star_mul a b]
    exact ⟨w,hr.mul hs hw,hh⟩
  | @inv u a _ hn ih =>
    obtain ⟨y,hy,hp⟩ := hd
    obtain ⟨v,hv,hc⟩ := ih hy
    obtain ⟨w,hw,hh⟩ := h.liftInv _ _ _ ⟨⟨u,hy⟩,hv.drawn,hc⟩ hp
    have hs : star a≠0 := fun he => hn ((NativeGaussianRational.star_involutive a).symm.trans
      ((congrArg star he).trans NativeGaussianRational.star_zero))
    rw [show star a⁻¹=(star a)⁻¹ from NativeGaussianRational.star_inv a]
    exact ⟨w,hv.inv hs hw,hh⟩

end FiniteDrawings

section
open NativeCompletedScalarAlgebra (star_zero star_one star_add star_mul star_neg)
open NativeCauchyScalars (imag CompletedScalar)

theorem chart_drawn (C : ChartMap Q) (hi : Radial Q C.E i) (h : Drawn Q C.E C.F i x) :
    ∃ a, x=C.axisPoint a := by
  apply (C.axis _).mp
  obtain ⟨t,ht⟩ := h
  cases t with
  | zero => exact .inr (fun ⟨z,_,hz⟩ => ht z hz)
  | one => exact .inl (Eq.symm ht)
  | imag => exact (show x=i from ht).symm ▸ hi
  | neg _ =>
    obtain ⟨_,_,_,_,_,_,_,hg,_⟩ := ht
    exact hg.2.1
  | add _ _ =>
    obtain ⟨_,_,_,_,hp⟩ := ht
    exact hp.1
  | mul _ _ =>
    obtain ⟨_,_,_,_,_,_,hg,_⟩ := ht
    exact hg.2.1
  | inv _ =>
    obtain ⟨_,_,_,_,_,hg,_⟩ := ht
    exact hg.2.1

theorem chart_drawPair (C : ChartMap Q) {u : X} (h : DrawPair Q C.E C.F i x u) :
    ∃ a, x=C.axisPoint a ∧ u=C.axisPoint (NativeCompletedScalarAlgebra.star a) := by
  obtain ⟨a,rfl⟩ := (C.axis x).mp h.2.2.1
  exact ⟨a,rfl,(C.conjugate _ _).mp h.2.2⟩

theorem chart_finite (C : ChartMap Q) : FiniteDrawings Q C.E C.F (C.axisPoint imag) := by
  refine ⟨⟨⟨_,(C.origin _).mpr rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact ⟨_,(C.opposite 1 _).mpr rfl,(C.times imag imag _).mpr
      (congrArg C.axisPoint NativeCompletedPhaseCoverage.imag_square.symm)⟩
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := chart_drawn C (C.on_axis _) hx
    obtain ⟨b,rfl⟩ := chart_drawn C (C.on_axis _) hy
    exact ⟨_,(C.plus _ _ _).mpr rfl⟩
  · intro x y hx hy
    obtain ⟨a,rfl⟩ := chart_drawn C (C.on_axis _) hx
    obtain ⟨b,rfl⟩ := chart_drawn C (C.on_axis _) hy
    exact ⟨_,(C.times _ _ _).mpr rfl⟩
  · intro o ho
    rw [(C.origin _).mp ho,C.conjugate,star_zero]
  · exact (C.conjugate 1 _).mpr (congrArg C.axisPoint star_one.symm)
  · exact ⟨_,(C.opposite imag _).mpr rfl,(C.conjugate imag _).mpr
      (congrArg C.axisPoint NativeCompletedPhaseCoverage.imag_skew.symm)⟩
  · intro x u z h hz
    obtain ⟨a,rfl,rfl⟩ := chart_drawPair C h
    obtain rfl := (C.opposite _ _).mp hz
    exact ⟨_,(C.opposite _ _).mpr rfl,(C.conjugate _ _).mpr (congrArg C.axisPoint (star_neg a).symm)⟩
  · intro x u y v z h k hz
    obtain ⟨a,rfl,rfl⟩ := chart_drawPair C h
    obtain ⟨b,rfl,rfl⟩ := chart_drawPair C k
    obtain rfl := (C.plus _ _ _).mp hz
    exact ⟨_,(C.plus _ _ _).mpr rfl,(C.conjugate _ _).mpr (congrArg C.axisPoint (star_add a b).symm)⟩
  · intro x u y v z h k hz
    obtain ⟨a,rfl,rfl⟩ := chart_drawPair C h
    obtain ⟨b,rfl,rfl⟩ := chart_drawPair C k
    obtain rfl := (C.times _ _ _).mp hz
    exact ⟨_,(C.times _ _ _).mpr rfl,(C.conjugate _ _).mpr (congrArg C.axisPoint (star_mul a b).symm)⟩
  · intro n
    exact ⟨_,_,(C.numeral (n+1) _).mpr rfl,(C.inverse _ _).mpr
      ⟨NativeCauchyScalars.cast_nat_ne_zero (Nat.succ_ne_zero n),rfl⟩⟩
  · intro x u z h hz
    obtain ⟨a,rfl,rfl⟩ := chart_drawPair C h
    obtain ⟨hn,rfl⟩ := (C.inverse _ _).mp hz
    have hs : NativeCompletedScalarAlgebra.star a≠0 := fun he => hn
      ((NativeCompletedScalarAlgebra.star_involutive a).symm.trans
        ((congrArg NativeCompletedScalarAlgebra.star he).trans star_zero))
    exact ⟨_,(C.inverse _ _).mpr ⟨hs,rfl⟩,(C.conjugate _ _).mpr
      (congrArg C.axisPoint (NativeCauchyScalars.star_inverse a).symm)⟩

end

#print axioms FiniteDrawings
#print axioms FiniteDrawings.origin
#print axioms FiniteDrawings.total
#print axioms FiniteDrawings.conjugate
#print axioms chart_finite
end Concise.NativeIncidenceDiagram

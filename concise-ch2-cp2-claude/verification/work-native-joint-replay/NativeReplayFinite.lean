import NativePolarSolution

/-! The imaginary mark gives an origin. Only grids with second entry
one need to meet the unit strip. Only products returning one have to
propagate conjugacy backwards. There is no test of the characteristic
or of the square of the imaginary mark in this list. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Grid Origin Radial Plus Times Opposite Inverse Conjugate Numeral)
open NativeGaussianRational (Scalar star)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {a b : Scalar}

structure LeanDrawings (Q : X → X → Prop) (e f i : X) : Prop where
  sum : ∀ x y, Drawn Q e f i x → Drawn Q e f i y → ∃ z, Plus Q e f x y z
  product : ∀ x y, Drawn Q e f i x → Drawn Q e f i y → ∃ z, Times Q e f x y z
  fixZero : ∀ o, Origin Q o → Conjugate Q e f o o
  fixOne : Conjugate Q e f e e
  reverseImag : ∃ j, Opposite Q e f i j ∧ Conjugate Q e f i j
  liftNeg : UnaryLift Q e f i (Opposite Q e f)
  liftAdd : BinaryLift Q e f i (Plus Q e f)
  liftMul : BinaryLift Q e f i (Times Q e f)
  vertical : ∀ x z, Drawn Q e f i x → Grid Q e f x e z → Radial Q f z → Origin Q x
  project : ∀ x z, Drawn Q e f i x → Grid Q e f x e z → ¬ Radial Q f z →
    ∃ u y, Grid Q e f e y u ∧ Radial Q u z
  cancel : ∀ x u y, DrawPair Q e f i x u → Times Q e f x y e →
    ¬ Origin Q u ∧ ∀ v, Times Q e f u v e → Conjugate Q e f y v

theorem GeometricDrawings.leanDrawings (h : GeometricDrawings Q e f i) :
    LeanDrawings Q e f i := by
  have he : DrawPair Q e f i e e := ⟨⟨.one,rfl⟩,⟨.one,rfl⟩,h.fixOne⟩
  exact ⟨h.sum,h.product,h.fixZero,h.fixOne,h.reverseImag,h.liftNeg,h.liftAdd,h.liftMul,
    h.vertical,fun _ z _ _ => h.project z,
    fun x u y hx => h.cancel x u e e y hx he h.unit⟩

theorem chart_leanDrawings (C : ChartMap Q) :
    LeanDrawings Q C.E C.F (C.axisPoint NativeCauchyScalars.imag) :=
  (chart_geometric C).leanDrawings

namespace LeanDrawings
variable (h : LeanDrawings Q e f i)
include h

theorem origin : ∃ o, Origin Q o := by
  obtain ⟨_,⟨o,ho,_⟩,_⟩ := h.reverseImag
  exact ⟨o,ho⟩

theorem plus (hx : Written Q e f i a x) (hy : Written Q e f i b y) :
    ∃ z, Plus Q e f x y z := h.sum _ _ hx.drawn hy.drawn

theorem times (hx : Written Q e f i a x) (hy : Written Q e f i b y) :
    ∃ z, Times Q e f x y z := h.product _ _ hx.drawn hy.drawn

theorem invert (hx : Drawn Q e f i x) (hn : ¬ Origin Q x) :
    ∃ y, Inverse Q e f x y := by
  obtain ⟨_,_,z,_,hg,_⟩ := h.sum x e hx ⟨.one,rfl⟩
  obtain ⟨u,y,hu,hr⟩ := h.project x z hx hg (fun hz => hn (h.vertical x z hx hg hz))
  exact ⟨y,z,u,hg,hu,hr⟩

theorem liftInv : UnaryLift Q e f i (Inverse Q e f) := by
  intro x u y hx hy
  obtain ⟨hn,hv⟩ := h.cancel _ _ y hx hy
  obtain ⟨v,ht⟩ := h.invert hx.2.1 hn
  exact ⟨v,ht,hv v ht⟩

theorem numeral (n : Nat) : ∃ x, Numeral Q e f n x := by
  induction n with
  | zero => exact h.origin
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := h.plus (written_numeral hx) Written.one
    exact ⟨y,x,hx,hy⟩

/-- Conjugation is available before any uniqueness or limit theorem.
Only the finite drawing cases of the earlier induction are needed. -/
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

end LeanDrawings

#print axioms LeanDrawings
#print axioms GeometricDrawings.leanDrawings
#print axioms chart_leanDrawings
#print axioms LeanDrawings.origin
#print axioms LeanDrawings.invert
#print axioms LeanDrawings.liftInv
#print axioms LeanDrawings.conjugate
end Concise.NativeIncidenceDiagram

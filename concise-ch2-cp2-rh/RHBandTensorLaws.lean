import RHBandTensor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- A prescribed band and rank determine a count n and a signed
    determinant exponent -n, with weight x. -/
theorem band_piece (w : rw_marked Q e o f M D P)
    (km : Within Q e o k m) :
    ∃ n a x, rc_count Q e o n ∧ IntrinsicSum Q n k m ∧
      IntrinsicSum Q n a o ∧ Whole Q e o a ∧ CentralWeight Q a k x := by
  obtain ⟨n,hn,kn⟩ := km
  obtain ⟨a,na⟩ := (an_group w).reversible.onto n o
  obtain ⟨x,wa⟩ := band_central_total w a k
  exact ⟨n,a,x,hn,an_swap w kn,na,whole_neg w (.inl hn) na,wa⟩

/-- One signed count z is the common central weight of all labels
    (a+b+j,k+l-2j) with j bounded by k and l. -/
theorem band_tensor_common (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hk : rc_count Q e o k)
    (hb : Whole Q e o b) (hl : rc_count Q e o l)
    (wa : CentralWeight Q a k x) (wb : CentralWeight Q b l y) :
    ∃ z, Whole Q e o z ∧ IntrinsicSum Q x y z ∧
      ∀ j, rc_count Q e o j → Within Q e o j k → Within Q e o j l →
        ∃ c m, Whole Q e o c ∧ rc_count Q e o m ∧
          BandTensor Q a k b l j c m ∧ CentralWeight Q c m z := by
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  have hz := whole_add w (band_central_whole w ha hk wa) (band_central_whole w hb hl wb) xy
  refine ⟨z,hz,xy,?_⟩
  intro j hj jk jl
  obtain ⟨c,m,hc,hm,prod⟩ := band_tensor_total w ha hb hj jk jl
  exact ⟨c,m,hc,hm,prod,band_tensor_weight w wa wb prod xy⟩

/-- Negating each input label by (a,k) ↦ (-a-k,k) and keeping the
    tensor index fixed produces the opposite of the original output. -/
theorem band_tensor_opposite (w : rw_marked Q e o f M D P)
    (ap : IntrinsicSum Q a i p) (pk : IntrinsicSum Q p k o)
    (bq : IntrinsicSum Q b z q) (ql : IntrinsicSum Q q l o)
    (prod : BandTensor Q a k b l j c m) :
    ∃ d t, BandTensor Q i k z l j d m ∧ IntrinsicSum Q c d t ∧ IntrinsicSum Q t m o := by
  obtain ⟨s,u,v,ab,sj,ju,jv,uv⟩ := prod
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,ih⟩ := add i z
  obtain ⟨d,xj⟩ := add x j
  obtain ⟨n,pq⟩ := add p q
  obtain ⟨r,kl⟩ := add k l
  obtain ⟨y,jj⟩ := add j j
  obtain ⟨t,ny⟩ := add n y
  have sx := raq_medial w ap bq ab ih pq
  have ym := raq_medial w ju jv jj uv kl
  have nr := raq_neg_add w pk ql pq kl
  exact ⟨d,t,⟨x,u,v,ih,xj,ju,jv,uv⟩,raq_medial w sx jj sj xj ny,defect_assoc w ny ym nr⟩

def TensorLaws (Q : X → X → Prop) (e o : X) :=
  ∃ p q, IntrinsicSum Q e e p ∧ IntrinsicSum Q p e q ∧ ro_positive Q e o q ∧
    (∀ k m, Within Q e o k m →
      ∃ n a x, rc_count Q e o n ∧ IntrinsicSum Q n k m ∧
        IntrinsicSum Q n a o ∧ Whole Q e o a ∧ CentralWeight Q a k x) ∧
    (∀ n k m a x, IntrinsicSum Q n k m → IntrinsicSum Q n a o → CentralWeight Q a k x →
      (∀ d, IntrinsicSum Q m m d → ∃ t, am_mul Q e o q k t ∧ IntrinsicSum Q d x t) ∧
      ∀ j l b y, IntrinsicSum Q j l m → IntrinsicSum Q j b o →
        CentralWeight Q b l y → IntrinsicSum Q k e l → IntrinsicSum Q x q y) ∧
    (∀ a k b l j c m x y z, CentralWeight Q a k x → CentralWeight Q b l y →
      BandTensor Q a k b l j c m → IntrinsicSum Q x y z → CentralWeight Q c m z) ∧
    (∀ a k b l i z j c m p' q', IntrinsicSum Q a i p' → IntrinsicSum Q p' k o →
      IntrinsicSum Q b z q' → IntrinsicSum Q q' l o → BandTensor Q a k b l j c m →
      ∃ d t, BandTensor Q i k z l j d m ∧ IntrinsicSum Q c d t ∧ IntrinsicSum Q t m o) ∧
    ∀ a k, Whole Q e o a → rc_count Q e o k →
      (∃ x, CentralWeight Q a k x ∧ ∀ y, CentralWeight Q a k y → y = x) ∧
      ∀ x, CentralWeight Q a k x →
        (∃ b t d, Whole Q e o b ∧ CentralWeight Q b k t ∧
          IntrinsicSum Q a b d ∧ IntrinsicSum Q d k o ∧ IntrinsicSum Q x t o) ∧
        ∀ b l y, Whole Q e o b → rc_count Q e o l → CentralWeight Q b l y →
          ∃ z, Whole Q e o z ∧ IntrinsicSum Q x y z ∧
            ∀ j, rc_count Q e o j → Within Q e o j k → Within Q e o j l →
              ∃ c m, Whole Q e o c ∧ rc_count Q e o m ∧
                BandTensor Q a k b l j c m ∧ CentralWeight Q c m z

theorem tensor_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    TensorLaws Q e o := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ee⟩ := add e e
  obtain ⟨q,pe⟩ := add p e
  refine ⟨p,q,ee,pe,three_positive w ee pe,fun _ _ => band_piece w,?_,
    fun _ _ _ _ _ _ _ _ _ _ => band_tensor_weight w,
    fun _ _ _ _ _ _ _ _ _ _ _ => band_tensor_opposite w,?_⟩
  · intro n k m a x nk na wa
    exact ⟨fun _ => band_bidegree w ee pe nk na wa,
      fun _ _ _ _ jl jb => band_adjacent w ee pe nk na jl jb wa⟩
  intro a k ha hk
  obtain ⟨x,wa⟩ := band_central_total w a k
  have rx := am_star_axis w (whole_real w (band_central_whole w ha hk wa))
  refine ⟨⟨x,wa,fun _ wy => pin (rw_exact pin rx) (band_central_single w wy wa)⟩,?_⟩
  intro y wy
  exact ⟨band_tensor_dual w ha hk wy,
    fun _ _ _ hb hl => band_tensor_common w ha hk hb hl wy⟩

#print axioms band_piece
#print axioms band_tensor_common
#print axioms band_tensor_opposite
#print axioms TensorLaws
#print axioms tensor_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

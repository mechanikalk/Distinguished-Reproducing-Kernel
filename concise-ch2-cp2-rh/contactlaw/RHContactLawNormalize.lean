import RHContactLawResidual


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

variable {A₁ A₂ A₃ U₁ U₂ U₃ Z₁ Z₂ : X × X × X}

/-- Clear the diagonal denominator in the normalized product.
    In symbols, d=p s, s=q a, t=r b and d t=(p q r)(a b). -/
theorem contactlaw_normalize (w : rw_marked Q e o f M D P)
    (rq : Aligned Q e q) (rr : Aligned Q e r)
    (rs : Aligned Q e s) (rt : Aligned Q e t)
    (np : ¬ SameRow Q p o) (nq : ¬ SameRow Q q o) (nr : ¬ SameRow Q r o)
    (pd : am_mul Q e o p s d) :
    ∃ i j a b c, am_mul Q e o p q i ∧ am_mul Q e o i r j ∧
      am_mul Q e o q a s ∧ am_mul Q e o r b t ∧ am_mul Q e o a b c ∧
      ¬ SameRow Q j o ∧ ∀ x, am_mul Q e o d t x ↔ am_mul Q e o j c x := by
  obtain ⟨a,aq⟩ := ap_divide w rq rs nq
  obtain ⟨b,br⟩ := ap_divide w rr rt nr
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w aq) b
  obtain ⟨i,pq,_⟩ := am_total w (ad_axis w pd) q
  obtain ⟨j,ir,_⟩ := am_total w (am_closed w pq rq) r
  have ni := fun h => ((am_zero w pq).mp h).elim np nq
  have nj := fun h => ((am_zero w ir).mp h).elim ni nr
  have qa := aq_comm w aq rq
  have rb := aq_comm w br rr
  have ia := am_compose w pq qa pd
  refine ⟨i,j,a,b,c,pq,ir,qa,rb,ab,nj,?_⟩
  intro x
  refine ⟨?_,fun jc => aq_quad w ir ab ia rb jc⟩
  intro dt
  obtain ⟨_,jc,_⟩ := am_total w (am_closed w ir rr) c
  exact am_move w jc am_refl am_refl (am_congr w (aq_quad w ir ab ia rb jc) dt am_refl am_refl)

/-- The normalized determinant is the unique quotient row
    even when the resulting determinant vanishes. -/
theorem contactlaw_quotient (w : rw_marked Q e o f M D P)
    (nj : ¬ SameRow Q j o) (jc : am_mul Q e o j c x)
    (jy : am_mul Q e o j y x) : SameRow Q y c :=
  (am_cancel w nj jy jc).mpr am_refl

#print axioms contactlaw_normalize
#print axioms contactlaw_quotient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

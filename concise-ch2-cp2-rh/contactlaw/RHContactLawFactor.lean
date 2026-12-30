import RHContactLawNormalize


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

/-- Both forms of the three-column Schur determinant formula.
    The residuals are obtained from the entries by solving the
    two leading systems. No Hermitian or positivity test is needed. -/
theorem contactlaw_factor (w : rw_marked Q e o f M D P) :
    ∀ (A₁ A₂ A₃ : X × X × X) d, hp_axes Q e A₁ → hp_axes Q e A₂ → hp_axes Q e A₃ →
    hp_minor Q e o A₁.1 A₁.2.1 A₂.1 A₂.2.1 d → ¬ SameRow Q A₁.1 o → ¬ SameRow Q d o →
    ∃ l b s Z, am_mul Q e o l A₁.1 A₂.1 ∧ am_mul Q e o l A₁.2.1 b ∧
      IntrinsicSum Q b s A₂.2.1 ∧ hp_axes Q e Z ∧ hp_mulVec Q e o A₁ A₂ (o,o,e) Z A₃ ∧
      am_mul Q e o A₁.1 s d ∧
      (∀ x, hp_det Q e o A₁ A₂ A₃ x ↔ am_mul Q e o d Z.2.2 x) ∧
      (∀ W, hp_axes Q e W → hp_mulVec Q e o A₁ A₂ (o,o,e) W A₃ → SameRow Q W.2.2 Z.2.2) ∧
      (¬ SameRow Q A₂.2.1 o → ¬ SameRow Q A₃.2.2 o →
        ∃ i j p q c, am_mul Q e o A₁.1 A₂.2.1 i ∧ am_mul Q e o i A₃.2.2 j ∧
          am_mul Q e o A₂.2.1 p s ∧ am_mul Q e o A₃.2.2 q Z.2.2 ∧ am_mul Q e o p q c ∧
          ¬ SameRow Q j o ∧ (∀ x, hp_det Q e o A₁ A₂ A₃ x ↔ am_mul Q e o j c x) ∧
          ∀ x y, hp_det Q e o A₁ A₂ A₃ x → am_mul Q e o j y x → SameRow Q y c) := by
  intro A₁ A₂ A₃ d ha hb hc minor np nd
  obtain ⟨l,b,s,la,lb,bs,rs,second⟩ := contactlaw_second w ha hb np
  have pd := (second d).mp minor
  have vol := contactlaw_extend w ha hb minor
  obtain ⟨Z,hz,act⟩ := contactlaw_solve w vol nd hc
  have factor := contactlaw_third w vol hc hz act
  refine ⟨l,b,s,Z,la,lb,bs,hz,act,pd,factor,?_,?_⟩
  · intro W hw act'
    obtain ⟨x,det⟩ := hp_det_total w ha hb hc
    exact contactlaw_quotient w nd ((factor x).mp det)
      ((contactlaw_third w vol hc hw act' x).mp det)
  intro nq nr
  obtain ⟨i,j,p,q,c,pi,ij,ps,qt,pq,nj,eq⟩ :=
    contactlaw_normalize w hb.2.1 hc.2.2 rs hz.2.2 np nq nr pd
  exact ⟨i,j,p,q,c,pi,ij,ps,qt,pq,nj,fun x => (factor x).trans (eq x),
    fun x _ det => contactlaw_quotient w nj ((eq x).mp ((factor x).mp det))⟩

#print axioms contactlaw_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

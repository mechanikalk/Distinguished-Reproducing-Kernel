import RHReportResidual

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


/-- A certificate at one positive nonunit suffices. There is no
    rationality assumption on s. The right side asks for a particular
    equality of signed powers after one nonzero clearing. -/
theorem report_one_norm (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (ne : ¬ SameRow Q n e) (s : X) :
    Critical Q e o s ↔ ∃ t u d k m, am_star Q e o s t ∧ IntrinsicSum Q s t u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧ IntrinsicSum Q k m o ∧
      ∃ g a, am_mul Q e o n g e ∧ rpow_at Q e o g d a ∧ WeightValue Q e o n m a := by
  constructor
  · rintro ⟨t,star,st⟩
    obtain ⟨m,em⟩ := (an_group w).reversible.onto e o
    obtain ⟨g,rg,_,_,ng,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
    have weight : WeightValue Q e o n m g :=
      ⟨e,o,n,e,an_swap w em,rpow_one w (ad_axis w ng),rpow_zero (ad_axis w ng),am_reverse w ng⟩
    exact ⟨t,e,e,e,m,star,st,count_one w,am_one_live w,am_one_left,em,g,g,ng,rpow_one w rg,weight⟩
  rintro ⟨t,u,d,k,m,star,st,hd,nd,du,km,g,a,ng,ga,weight⟩
  obtain ⟨r,md⟩ := (an_group w).reversible.toProbeSum.total m d
  have p : ∀ b, b = n → ro_positive Q e o b := fun _ h => h.symm ▸ pn
  have eq := (report_residual_test w p ⟨n,rfl,ne⟩ st hd nd du km md).2
  exact ⟨t,star,eq.mp (by rintro _ rfl; exact ⟨g,a,ng,ga,weight⟩)⟩

/-- The norm of 1+i detects exactly the same fixed set as all nonzero
    Gaussian norms with one shared denominator. Either turn works. -/
theorem report_gaussian (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    let N := fun n => ∃ z, Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ NormAt Q e o z n
    ∃ p n, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ Atom Q e o i p ∧ NormAt Q e o p n ∧
    ∀ s, (Critical Q e o s ↔ ∃ t u d k m, am_star Q e o s t ∧ IntrinsicSum Q s t u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧ IntrinsicSum Q k m o ∧
      ∃ g a, am_mul Q e o n g e ∧ rpow_at Q e o g d a ∧ WeightValue Q e o n m a) ∧
    (Critical Q e o s ↔ ∃ t u d k m, am_star Q e o s t ∧ IntrinsicSum Q s t u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧ IntrinsicSum Q k m o ∧
      ∀ x, N x → ∃ g a, am_mul Q e o x g e ∧ rpow_at Q e o g d a ∧ WeightValue Q e o x m a) := by
  intro N
  have pos : ∀ n, N n → ro_positive Q e o n := by
    rintro n ⟨z,_,nz,zn⟩
    exact ⟨ro_diag w (norm_pair_axis w zn),fun no => nz ((norm_zero w zn).mp no)⟩
  obtain ⟨p,n,ei,ee,pn,atom⟩ := first_atom w hi
  have hn : N n := ⟨p,atom.1,atom.2.1,pn⟩
  have ne (h : SameRow Q n e) := ro_strict w (roc_next w ee) (am_rev h)
  refine ⟨p,n,ei,ee,atom,pn,?_⟩
  intro s
  have single := report_one_norm w (pos n hn) ne s
  refine ⟨single,?_,?_⟩
  · rintro ⟨t,star,st⟩
    obtain ⟨m,em⟩ := (an_group w).reversible.onto e o
    refine ⟨t,e,e,e,m,star,st,count_one w,am_one_live w,am_one_left,em,?_⟩
    intro x hx
    have px := pos x hx
    obtain ⟨g,rg,_,_,xg,_⟩ := am_inverse w (am_star_axis w (ro_self w px.1)) px.2
    exact ⟨g,g,xg,rpow_one w rg,e,o,x,e,an_swap w em,rpow_one w (ad_axis w xg),
      rpow_zero (ad_axis w xg),am_reverse w xg⟩
  rintro ⟨t,u,d,k,m,star,st,hd,nd,du,km,all⟩
  exact single.mpr ⟨t,u,d,k,m,star,st,hd,nd,du,km,all n hn⟩

#print axioms report_one_norm
#print axioms report_gaussian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

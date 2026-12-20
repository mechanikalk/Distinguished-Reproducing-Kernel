import ThermalBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Powers of a common base commute on recovered counts. -/
theorem thermal_exchange (w : rw_marked Q e o f M D P)
    (pa : rpow_at Q e o p a u) (pn : rpow_at Q e o p n v)
    (un : rpow_at Q e o u n z) : rpow_at Q e o v a z := by
  have ca := rpow_count pa
  obtain ⟨l,an,_⟩ := am_total w (am_star_axis w (rc_self w ca)) n
  obtain ⟨y,_,va,_⟩ := rpow_total w (rpow_axis w pn) ca
  have na := aq_comm w an (am_star_axis w (rc_self w (rpow_count pn)))
  exact rpow_move w va am_refl am_refl
    (rpow_unique w (thermal_iterate w pn va na) (thermal_iterate w pa un an))

/-- At index n the difference of the two diagonal powers is an
    actual weighted curvature reading on the n-fold product of y.
    The equality of b-th powers avoids any unprovided roots. -/
theorem thermal_summand (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (rn : rpow_at Q e o R n r) (sn : rpow_at Q e o S n s)
    (sw : IntrinsicSum Q s W r) :
    ∃ d z E J u A B C, K y y d ∧ K z z E ∧ rpow_at Q e o d n E ∧
      ResponseShell Q e o L E J ∧ Amplitude Q e o K z o u ∧
      rpow_at Q e o W b A ∧ rpow_at Q e o J b B ∧ rpow_at Q e o u a C ∧
      am_mul Q e o B C A := by
  obtain ⟨_,_,_,_,_,_,_,d,_,_,p,u,v,_,ry,_,uy,_,_,_,_,_,pb,pa,ve,vc,_⟩ := step
  have cn := rpow_count rn
  obtain ⟨z,H,T,E,F,J,U,rz,uz,_,_,dn,fn,un⟩ := thermal_repeat w k' l' ry uy cn
  obtain ⟨P₁,_,pn,_⟩ := rpow_total w pb.1 cn
  obtain ⟨l,rl,vn,_⟩ := rpow_total w (rpow_axis w pa) cn
  have le := (rpow_product w ve vn dn).mp rn
  have lf := (rpow_product w vc vn fn).mp sn
  obtain ⟨_,_,_,fj⟩ := thermal_coefficients w k' l' rz
  obtain ⟨m,lm,_⟩ := am_total w rl J
  have mw := (an_group w).cancel (ag_distrib w fj lf lm le) sw am_refl
  have lj := am_move w lm am_refl am_refl mw
  have rj := az_diff_axis w (rpow_axis w fn) (rpow_axis w dn) fj
  obtain ⟨A,B,C,wa,jb,uc,bc⟩ := thermal_cleared w
    (thermal_exchange w pb pn un) (thermal_exchange w pa pn vn) lj rj
  exact ⟨d,z,E,J,U,A,B,C,ry.2.2.1,rz.2.2.1,dn,rz.2.2.2.2,uz,wa,jb,uc,bc⟩

/-- The finite sum up to but excluding n. At each count i, add the
    measured width q times the difference of the two i-th powers.
    Neither a balance value nor an infinite limit occurs here. -/
def ShellSum (Q : X → X → Prop) (e o q R S n A : X) : Prop :=
  ∀ F : X → X → Prop,
    (∀ j k, SameRow Q j o → SameRow Q k o → F j k) →
    (∀ j k u v r s W p, F j u → IntrinsicSum Q j e k →
      rpow_at Q e o R j r → rpow_at Q e o S j s → IntrinsicSum Q s W r →
      am_mul Q e o q W p → IntrinsicSum Q u p v → F k v) → F n A

theorem thermal_sum_exists (w : rw_marked Q e o f M D P)
    (rq : Aligned Q e q) (rr : Aligned Q e R) (rs : Aligned Q e S)
    (cn : rc_count Q e o n) : ∃ A, ShellSum Q e o q R S n A := by
  refine rc_induct cn (fun n => ∃ A, ShellSum Q e o q R S n A) ?_ ?_
  · exact fun j jo => ⟨o,fun _ base _ => base j o jo am_refl⟩
  rintro j k cj ⟨u,prev⟩ jk
  obtain ⟨r,_,rn,_⟩ := rpow_total w rr cj
  obtain ⟨s,_,sn,_⟩ := rpow_total w rs cj
  obtain ⟨W,sw⟩ := (an_group w).reversible.onto s r
  obtain ⟨p,qp,_⟩ := am_total w rq W
  obtain ⟨v,up⟩ := (an_group w).reversible.toProbeSum.total u p
  exact ⟨v,fun F base step => step j k u v r s W p (prev F base step) jk rn sn sw qp up⟩

#print axioms thermal_exchange
#print axioms thermal_summand
#print axioms ShellSum
#print axioms thermal_sum_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

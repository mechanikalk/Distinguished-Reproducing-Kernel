import HXVisible

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z S T : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}

/-- Keep both actual components and the strict residual at the seventh
    power of the norm-two prime. Seven, fourteen and six are
    names specified solely by sums of the recovered unit. -/
def HXSeventh (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z b a c x v t s r y,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    IntrinsicSum Q e n q ∧ am_mul Q e o h h q ∧ am_mul Q e o i h d ∧
    am_mul Q e o d d z ∧ IntrinsicSum Q q z o ∧ ProbeTrace Q e o K L i d p o ∧
    IntrinsicSum Q q q b ∧ IntrinsicSum Q b e a ∧ IntrinsicSum Q a a c ∧
    rpow_at Q e o p a x ∧ ProbeTrace Q e o K L i d x o ∧
    HXVisible Q e o K L i x z a h v t s r y ∧ HXMass Q e o a v t s ∧
    am_mul Q e o a s e ∧ am_mul Q e o c r e ∧
    IntrinsicSum Q s y e ∧ am_mul Q e o a y b ∧ ro_positive Q e o y

theorem hx_seven (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HXSeventh Q e o K L i := by
  obtain ⟨p,n,q,h,d,z,ei,two,hp,pn,en,hh,ih,dd,qz,lead,_⟩ := hv_example w hi k' l'
  have add := (an_group w).reversible.toProbeSum.total
  have ce := count_one w
  have cq := rc_succ (rc_succ ce two) (an_swap w en)
  obtain ⟨b,qq⟩ := add q q
  obtain ⟨a,be⟩ := add b e
  obtain ⟨c,aa⟩ := add a a
  have ca := rc_succ (count_add w cq cq qq) be
  obtain ⟨x,_,pow,_⟩ := rpow_total w (gaussian_axis w hp.1) ca
  have zero := (hj_odd w k' l' hi hp pn dd lead pow).mpr ⟨q,b,cq,qq,be⟩
  obtain ⟨v,t,s,root,mass⟩ := (hx_trace w k' l' hi hp pn pow (associate_self w hi x) dd).mp zero
  obtain ⟨r,y,seen,rr,sy,py,_⟩ := hx_visible w root mass (ad_axis w hh) ih dd
  obtain ⟨_,_,_,_,unit,_,half,_,res⟩ := id mass
  obtain ⟨_,ay,le,_⟩ := res y sy
  have six := am_move w ay am_refl am_refl (rc_injective w le be am_refl)
  refine ⟨p,n,q,h,d,z,b,a,c,x,v,t,s,r,y,ei,two,hp,pn,en,hh,ih,dd,qz,lead,qq,be,aa,
    pow,zero,seen,mass,unit,(half c aa r).mp rr,sy,six,py,?_⟩
  intro yo
  have bo := (am_zero w six).mpr (.inr yo)
  have qo := (ro_proper w (roc_nonnegative w cq) (roc_nonnegative w cq)
    ((ag_rows w am_refl am_refl bo).mp qq)).1
  exact am_one_live w (ro_proper w (ro_unit w).1 (roc_nonnegative w (rc_succ ce two))
    ((ag_rows w am_refl am_refl qo).mp en)).1

#print axioms HXSeventh
#print axioms hx_seven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import HKSigns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V Y Z : (X × (α → X)) × (X × (α → X))}

/-- Recover the normalized ordinate of every observed eigenpair,
    without requiring visibility at any particular place. -/
theorem hk_centered (w : rw_marked Q e o f M D P)
    (idx : IndexSum Q o I F) (hi : Turn Q e o i) (ev : HKEigen Q e o F R h U V) :
    HTEigen Q e o F R h U V ∧ HKNext Q e o F R U V ∧ am_star Q e o h h ∧
    ∃ d c v t s a, am_mul Q e o i h d ∧ IntrinsicSum Q c c e ∧ IntrinsicSum Q v v h ∧
      am_star Q e o v v ∧ am_mul Q e o i v t ∧ IntrinsicSum Q c t s ∧
      Aligned Q e s ∧ am_star Q e o s a ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      ∀ u, IntrinsicSum Q u u h → SameRow Q u v := by
  obtain ⟨full,next,real⟩ := hk_full w idx ev
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨c,v,t,s,a,data⟩ := hj_center w hi ih real
  exact ⟨full,next,real,d,c,v,t,s,a,ih,data⟩

/-- The same two readings are seen at a prime and its cube. At
    the square they cannot occur visibly, in any ordering. -/
theorem hk_three (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (norm : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q) (hh : am_mul Q e o h h q)
    (pp : am_mul Q e o p p m) (pm : am_mul Q e o p m x) :
    HKEndpoint Q e o K L i p h ∧ ¬ HKEndpoint Q e o K L i m h ∧ HKEndpoint Q e o K L i x h := by
  have rh := ad_axis w hh
  have rp := ad_axis w pp
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨z,qz,_⟩ := (an_group w).inverse q
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em qz)
  obtain ⟨_,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  obtain ⟨_,_,_,_,_,_,_,lead,_,next,live⟩ := hj_double w k' l' hi hp norm dd en qz pp fr
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have square := rpow_succ (rpow_one w rp) ee pp
  have cube := rpow_succ square be pm
  have val := (hk_trace w k' l' hi rh ih).mpr lead
  refine ⟨val,?_,(hk_pattern w k' l' hi hp rh val cube).mpr ⟨e,b,rpow_count (rpow_one w rp),ee,be⟩⟩
  intro other
  exact live (hj_agree w k' l' hi hp norm dd square am_refl next ((hk_trace w k' l' hi rh ih).mp other))

def HKExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q m x h g, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    am_mul Q e o p p m ∧ am_mul Q e o p m x ∧
    IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧ am_mul Q e o h h q ∧ am_mul Q e o g g q ∧
    HKBoth Q e o K L i p h g ∧ ¬ HKEndpoint Q e o K L i m h ∧ ¬ HKEndpoint Q e o K L i m g ∧
    HKBoth Q e o K L i x h g

theorem hk_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HKExample Q e o K L i := by
  obtain ⟨p,n,ei,two,norm,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨r,pr,pn⟩ := id norm
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  obtain ⟨m,pp,_⟩ := am_total w (ad_axis w pn) p
  obtain ⟨x,pm,_⟩ := am_total w (ad_axis w pn) m
  obtain ⟨h,g,hg,diff,_,_,hh,gg,_⟩ := ho_roots w k' l' pr pn en
  obtain ⟨first,no,cube⟩ := hk_three w k' l' hi hp norm en hh pp pm
  have other := (hk_three w k' l' hi hp norm en gg pp pm).2.1
  exact ⟨p,n,q,m,x,h,g,ei,two,hp,norm,en,pp,pm,hg,diff,hh,gg,
    hk_both w k' l' hi first hh gg diff,no,other,hk_both w k' l' hi cube hh gg diff⟩

#print axioms hk_centered
#print axioms hk_three
#print axioms HKExample
#print axioms hk_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

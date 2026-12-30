import BTDetect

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
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Two positions whose product is square give the same coefficient
    comparison, even when they use different divisor representatives. -/
theorem bt_agree (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (sp : BTSample Q e o n q d p)
    (hg : rc_count Q e o g) (pg : ¬ CountDvd Q e o p g)
    (hk : rc_count Q e o k) (pk : ¬ CountDvd Q e o p k)
    (left : BFBy Q e o g r) (right : BFBy Q e o k s)
    (nr : ¬ SameRow Q r o) (ns : ¬ SameRow Q s o)
    (rs : am_mul Q e o r s t) (sq : BPSquare Q e o t) :
    BTShift Q e o q p d g ↔ BTShift Q e o q p d k := by
  obtain ⟨hp,pn,pq,pd,_,spin⟩ := sp
  obtain ⟨b,hb,gk⟩ := cd_mul w hg hk
  have pb := fun div => (count_euclid w hp hg hk gk div).elim pg pk
  have bs := (bt_by w (bn_square w) (aq_live w rs nr ns) (bt_join w left right gk rs)).mp sq
  have pass := bt_pass w hi prime two en nn hp pn pq spin hb pb bs
  exact (bt_pair w hi prime two en nn hp pn pq spin hd pd hg pg hk pk gk).mp
    ((bt_shift w hi prime two en nn hp pn pq spin hd pd hb pb).mpr pass)

/-- Both choices in the companion pair must name the same positive
    position. The product of opposite positions is negative. -/
theorem bt_choice (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (jf : IntrinsicSum Q J F o)
    (vz : am_mul Q e o V Z F) (hg : rc_count Q e o g) (hk : rc_count Q e o k)
    (left : BFBy Q e o g V ∨ BFBy Q e o g Z) (right : BFBy Q e o k V ∨ BFBy Q e o k Z) :
    (BFBy Q e o g V ∧ BFBy Q e o k V) ∨ (BFBy Q e o g Z ∧ BFBy Q e o k Z) := by
  have pos : ∀ b x, rc_count Q e o b → BFBy Q e o b x → ro_real_square Q e o x := by
    rintro b x hb ⟨_,⟨u,hu,uu⟩,bs⟩
    exact ro_product w (roc_nonnegative w hb) ⟨u,zr_real w hu,uu⟩ bs
  have zero := fun (pv : ro_real_square Q e o V) (pz : ro_real_square Q e o Z) =>
    nJ (ro_proper w (roc_nonnegative w hJ) (ro_product w pv pz vz) jf).1
  rcases left with l|l
  · exact .inl ⟨l,right.resolve_right (fun r => zero (pos g V hg l) (pos k Z hk r))⟩
  exact .inr ⟨l,right.resolve_left (fun r => zero (pos k V hk r) (pos g Z hg l))⟩

#print axioms bt_agree
#print axioms bt_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

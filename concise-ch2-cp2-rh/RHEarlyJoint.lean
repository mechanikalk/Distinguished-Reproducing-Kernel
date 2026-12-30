import RHEarlyOpposite
import RHEarlyCriterion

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Both adjoint identities apply to the same motion at the same
    unit. The perpendicular motion is distinguished by reversing
    the comparison rather than preserving its order. -/
theorem early_joint (common : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) :
    ∃ o H R i n b, Origin Q o ∧ Contact.Paired Q H H ∧ hs_perp_motion Q R ∧
      H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n ∧
      am_star Q e o i b ∧ am_star Q e o n n ∧
      (∀ x y z, H x y → H y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a c, H x u → H y v → RawRead Q e u y a → RawRead Q e x v c →
        IntrinsicSum Q a c o) ∧
      (∀ x y u v r s, H x u → H u r → H y v → H v s → ∀ a,
        RawRead Q e r y a ↔ RawRead Q e x s a) ∧
      (∀ x y u v, H x u → H y v → Contact.Match Q u v x y ∧
        (∀ z t, H z t → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v t)) ∧
        (∀ a, am_mul Q e o a x y → am_mul Q e o a u v)) ∧
      (∀ x y u v, R x u → R y v → Contact.Match Q u v y x) ∧
      (∀ d, R e d → ¬ SameRow Q i d) ∧
      ∀ x y z u v l k, H x y → H y z → R x u → R u v → R y l → H u k →
        SameRow Q z v ∧ IntrinsicSum Q x z o ∧ IntrinsicSum Q x v o ∧ IntrinsicSum Q l k o := by
  obtain ⟨sym,loop,whole,R,S,f,j,tr,fe,ej,jj,quiet,both,M,y,m,fy,ye⟩ := common
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  obtain ⟨H,i,n,b,p,ei,step,nb,be,ne⟩ := turn
  have h := repeat_paired.mp p
  have sq := sc_join h h
  have run := ((raw_whole sym loop).mp whole).1
  exact ⟨o,H,R,i,n,b,zero,p,rot,ei,step,nb,be,ne,
    .inr ⟨H,H,pmv_of h,ei,be⟩,.inr ⟨_,_,pmv_of sq,⟨i,ei,step⟩,⟨b,nb,be⟩⟩,
    fun _ _ _ => early_half sym loop zero rot fe whole cover both slide oe p ei step nb be ne,
    fun _ _ _ _ _ _ => early_skew sym loop zero rot fe whole cover both slide oe p ei step nb be ne,
    fun _ _ _ _ _ _ => early_self sym loop zero rot fe whole cover both slide oe p ei step nb be ne,
    fun _ _ _ _ => early_operator_linear sym loop zero rot fe whole slide oe p,
    fun _ _ _ _ => early_pair_turn sym loop zero rot fe slide oe run,
    fun _ => early_distinct_turns loop rot p ei,
    fun _ _ _ _ _ _ _ => early_opposite sym loop zero rot fe whole cover both slide oe
      p ei step nb be ne⟩

#print axioms early_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

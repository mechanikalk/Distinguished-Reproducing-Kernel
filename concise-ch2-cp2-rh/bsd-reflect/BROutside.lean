import BRStep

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


def BROutside (Q : X → X → Prop) (e o R S c H : X) : Prop :=
  ∃ z Z, BRVisit Q e o R S c z Z ∧ BJPoint Q e o c z Z ∧ ¬ SameRow Q Z o ∧
    ∀ u, am_mul Q e o H z u → ¬ Whole Q e o u

/-- Each repetition consumes a factor two from any proposed common
    multiplier. The odd numerator persists even without reduction. -/
theorem br_outside (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j) (hc : Whole Q e o c)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∀ x y b a H, BRVisit Q e o R S c x y → BJPoint Q e o c x y → ¬ SameRow Q y o →
      am_mul Q e o b x a → Whole Q e o a → Whole Q e o b → ¬ BPEven Q e o n a →
      ¬ SameRow Q b o → am_mul Q e o d b H → BROutside Q e o R S c H := by
  let Test := fun d => ¬ SameRow Q d o →
    ∀ x y b a H, BRVisit Q e o R S c x y → BJPoint Q e o c x y → ¬ SameRow Q y o →
      am_mul Q e o b x a → Whole Q e o a → Whole Q e o b → ¬ BPEven Q e o n a →
      ¬ SameRow Q b o → am_mul Q e o d b H → BROutside Q e o R S c H
  have step : ∀ d, rc_count Q e o d → (∀ r, rc_count Q e o r → Smaller Q e o r d → Test r) →
      Test d := by
    intro D hD ih nD x y b a H visit pt ny bx ha hb oa nb db
    obtain ⟨z,Z,g,B,A,next,out,nZ,eg,bg,hB,nB,Bz,hA,oA⟩ :=
      br_step w two prime en nn hc visit pt ny bx ha hb oa
    rcases cd_decide w prime.1 hD with yes|no
    · obtain ⟨r,s,t,hr,nr,drop,hs,rt,Hs⟩ := bp_drop w prime bg eg nD db yes
      obtain ⟨p,U,path,endPt,live,miss⟩ := ih r hr drop nr z Z B A t next out nZ Bz hA hB oA nB rt
      refine ⟨p,U,path,endPt,live,?_⟩
      intro u xu hu
      obtain ⟨v,su,_⟩ := am_total w (am_star_axis w (whole_real w hs)) u
      exact miss v (am_compose w (aq_comm w Hs (ad_axis w su)) xu su) (whole_mul w hs hu su)
    exact ⟨z,Z,next,out,nZ,fun _ xu hu => no (bp_divides w prime hA oA nb bg eg Bz hD db xu hu)⟩
  exact row_count_descent w Test step hd nd

#print axioms BROutside
#print axioms br_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

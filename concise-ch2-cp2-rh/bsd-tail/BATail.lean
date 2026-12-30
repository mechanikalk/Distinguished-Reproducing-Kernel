import BAStack
import BAFilter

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- For any fixed finite omissions, the very same coefficients
    supply disjoint intervals as well as an eventual lower bound. -/
def BATail (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  (∀ a m, IntrinsicSum Q e e a → am_mul Q e o a a m →
    ∀ b, rc_count Q e o b → ¬ SameRow Q b o → ∃ n, BAInterval Q e o F m b n) ∧
  BAUnbounded Q e o F

theorem ba_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nj : ¬ SameRow Q j o) (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (th : am_mul Q e o t h g) :
    BATail Q e o (BUCoeff Q e o A B g) := by
  obtain ⟨hh,⟨u,pair,_,uh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have hg := count_mul w ht hh th
  have one := be_one w hA hB
  have early := (be_finite w hA hB one pair hh uh ht nt th j).mp fade
  have ug : CountDvd Q e o u g := cd_trans w uh ⟨t,ht,aq_comm w th (cd_axis w hh)⟩
  have blocks : ∀ a m, IntrinsicSum Q e e a → am_mul Q e o a a m →
      ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
        ∃ n, BAInterval Q e o (BUCoeff Q e o A B g) m b n := by
    intro a m two four b hb nb
    have ha := rc_succ (count_one w) two
    have na := ri_two_live w two
    obtain ⟨d,hd,nd,cover⟩ := count_common_multiple w hb
    obtain ⟨r,hr,dg⟩ := cd_mul w hd hg
    have test := (be_finite w hA hB one pair hg ug hd nd dg j).mp early
    have out := bu_data w (bu_law w hA hB hr)
    have unit : BUCoeff Q e o A B r e e := bu_start am_refl am_refl
    exact ba_interval w two four out unit
      (fun _ _ _ => ba_filter w hA hB hg hd dg)
      (fun i _ hi ni ne ib => ba_blank w hA hB hg hd dg hi ni ne (cover i hi ni ib)) hb nb
      (ba_small w out unit nj test (count_mul w ha ha four) (aq_live w four na na))
  have hu := rc_succ (count_one w) pair
  have nu := ri_two_live w pair
  obtain ⟨m,hm,four⟩ := cd_mul w hu hu
  exact ⟨blocks,ba_unbounded w (bu_data w (bu_law w hA hB hg)) hm
    (aq_live w four nu nu) (blocks u m pair four)⟩

#print axioms BATail
#print axioms ba_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

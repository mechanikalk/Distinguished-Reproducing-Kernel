import BPoPair
import BPoCrowd
import BPoFree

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

/-- At the scale r = 2h, a cleared multiple of r cannot equal the
    original nonzero mask, since that would clear one half at odd scale. -/
theorem bpo_miss (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hn : am_mul Q e o h n r) (bad : BPoMultiple Q e o n r h) : False := by
  obtain ⟨a,ca,ra⟩ := bad
  obtain ⟨_,na,_⟩ := am_total w (cd_axis w prime.1) a
  exact bpo_no_unit w ⟨a,ca,am_move w na am_refl am_refl
    ((am_cancel w nh (bhc_assoc w hn na ra) (am_one_right w (cd_axis w hh))).mpr am_refl)⟩

/-- Among r+1 distinct abscissas, either one is a pole or one of
    the two secants at a pair returns a pole. The input marks and
    the possible chord are retained, to permit restriction to a span. -/
def BPoFound (Q : X → X → Prop) (e o A B n : X) (F : X → X → Prop) : Prop :=
  (∃ x y, F x y ∧ BPoAt Q e o n n x) ∨
  ∃ x y u v z, F x y ∧ F u v ∧ ¬ SameRow Q x u ∧
    BULine Q e o A B x u z ∧ BPoAt Q e o n n z

theorem bpo_extract (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hn : am_mul Q e o h n r)
    (rs : IntrinsicSum Q r e s) (list : BVList Q e o A B s F) :
    BPoFound Q e o A B n F := by
  rcases bpo_choose w prime list with hit|⟨d,hd,od,all⟩
  · exact .inl hit
  have hh := ((bu_mask w hA hB).2 h mask).1
  have hr := count_mul w hh prime.1 hn
  obtain ⟨x,y,u,v,g,a,xy,uv,ne,xg,dg,ra⟩ := bpo_crowd w hr (aq_live w hn nh prime.2.1) rs list hd all
  obtain ⟨b,dx,hb⟩ := all x y xy
  obtain ⟨c,du,hc⟩ := all u v uv
  have pair := bpo_pair w two prime hA hB mask hr (bpo_member w list xy) (bpo_member w list uv)
    ne ⟨d,b,hd,od,dx,hb⟩ ⟨d,c,hd,od,du,hc⟩ xg (bpo_convert w prime hd od dg ra)
  obtain ⟨z,line,hit⟩ := pair.resolve_right (bpo_miss w prime hh nh hn)
  exact .inr ⟨x,y,u,v,z,xy,uv,ne,line,hit⟩

#print axioms bpo_miss
#print axioms BPoFound
#print axioms bpo_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

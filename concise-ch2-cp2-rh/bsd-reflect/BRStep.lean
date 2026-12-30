import BRTangent
import BRLive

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


/-- Retain only repeated contacts. The two inputs have to be the
    very same point. A full line-closed family accepts all such visits. -/
def BRVisit (Q : X → X → Prop) (e o a b c x y : X) : Prop :=
  ∀ S : X → X → Prop, S a b →
    (∀ x y z Z, BJPoint Q e o c x y → BJPoint Q e o c z Z →
      BJThird Q e o a x y x y z → S x y → S z Z) → S x y

theorem br_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j) (hc : Whole Q e o c)
    (visit : BRVisit Q e o R S c x y) (pt : BJPoint Q e o c x y) (ny : ¬ SameRow Q y o)
    (bx : am_mul Q e o b x a) (ha : Whole Q e o a) (hb : Whole Q e o b)
    (oa : ¬ BPEven Q e o n a) :
    ∃ z Z g B A, BRVisit Q e o R S c z Z ∧ BJPoint Q e o c z Z ∧ ¬ SameRow Q Z o ∧
      BPEven Q e o n g ∧ am_mul Q e o b g B ∧ Whole Q e o B ∧ ¬ SameRow Q B o ∧
      am_mul Q e o B z A ∧ Whole Q e o A ∧ ¬ BPEven Q e o n A := by
  have grp := an_group w
  obtain ⟨m,rm,hit,_⟩ := bp_slope_contact w pt.1 pt.2.1 ny
  obtain ⟨l,xx⟩ := grp.reversible.toProbeSum.total x x
  obtain ⟨u,mm,_⟩ := am_total w (zr_axis w rm) m
  obtain ⟨z,lz⟩ := grp.reversible.onto l u
  obtain ⟨Z,out⟩ := br_tangent w pt rm hit xx lz mm
  obtain ⟨g,B,A,eg,bg,hB,nB,Bz,hA,oA⟩ := bp_grow w two prime en nn hc pt.2.2 hit bx ha hb oa xx lz mm
  obtain ⟨_,hs,ns⟩ := id eg
  have hg := whole_mul w (.inl prime.1) hs ns
  have eB := bp_even_times w eg hb (aq_comm w bg (am_star_axis w (whole_real w hg)))
  have live := br_live w prime hc out Bz eB hA oA
  refine ⟨z,Z,g,B,A,?_,out,live,eg,bg,hB,nB,Bz,hA,oA⟩
  intro F start step
  exact step x y z Z pt out ⟨m,l,u,xx,lz,mm,.inr ⟨am_refl,hit⟩⟩ (visit F start step)

#print axioms BRVisit
#print axioms br_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

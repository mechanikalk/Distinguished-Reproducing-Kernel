import BZCount
import BZOdd
import BZNegative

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

/-- For every live negative abscissa, its magnitude is a rational
    square times a divisor of 3d². If the multiplier is prime,
    that prime must divide three or the parameter. -/
theorem bz_classes (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hd : rc_count Q e o d) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (dual : BZDual Q e o A J V B) (Vr : IntrinsicSum Q V r o)
    (nr : ¬ SameRow Q r o) (pos : ro_real_square Q e o r) :
    (∃ g, rc_count Q e o g ∧ CountDvd Q e o g J ∧ BFBy Q e o g r) ∧
    ∀ p, CountPrime Q e o p → BFBy Q e o p r → CountDvd Q e o p q ∨ CountDvd Q e o p d := by
  have grp := an_group w
  have total := grp.reversible.toProbeSum.total
  have hq := (count_prime_three w two (an_swap w en)).1
  have hA := count_mul w hq hd qd
  have hJ := count_mul w hA hd Ad
  obtain ⟨z,_,aa⟩ := cd_mul w hA hA
  have qJ := bhc_assoc w qd (aq_comm w Ad (cd_axis w hd)) aa
  obtain ⟨i,jj⟩ := total J J
  obtain ⟨l,ii⟩ := total i i
  have ij := ad_right w grp (an_swap w en) ((ri_double w two).mpr jj) am_one_left qJ
  have zz := defect_assoc w ij jj ii
  obtain ⟨h,AA⟩ := total A A
  obtain ⟨t,u,v,rt,sq,ur,ht⟩ := bz_negative w (zr_whole w (.inl hA)) aa zz jj ii AA dual Vr nr
  have witness := bz_count w (count_add w hA hA AA) nr pos rt hJ (zr_neg w dual.1 Vr) sq ur ht
  refine ⟨witness,?_⟩
  intro p prime right
  obtain ⟨g,hg,gj,left⟩ := witness
  rcases cd_decide w prime.1 hg with pg|odd
  · rcases count_euclid w prime hA hd Ad (cd_trans w pg gj) with pa|pd
    · exact count_euclid w prime hq hd qd pa
    exact .inr pd
  exact False.elim (bz_odd w prime hg odd nr left right)

/-- One question for each member, without a distinguished point or
    chord. Does its second cubic have a live value V = −p x²? -/
def BZClass (Q : X → X → Prop) (e o A J p : X) : Prop :=
  ∃ V B r, BZDual Q e o A J V B ∧ IntrinsicSum Q V r o ∧ ¬ SameRow Q r o ∧ BFBy Q e o p r

theorem bz_even (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (prime : CountPrime Q e o n)
    (hd : rc_count Q e o d) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (yes : BZClass Q e o A J n) : CountDvd Q e o n d := by
  obtain ⟨V,B,r,dual,Vr,nr,byTwo⟩ := yes
  obtain ⟨_,⟨x,rx,xx⟩,nz⟩ := id byTwo
  have pos := ro_product w (roc_nonnegative w prime.1) ⟨x,zr_real w rx,xx⟩ nz
  have law := (bz_classes w two en hd qd Ad dual Vr nr pos).2 n prime byTwo
  exact law.resolve_left (fun div => bp_odd_one w prime
    (bhc_signed (cd_diff w prime.1 (count_one w) (cd_self w prime.1) div (an_swap w en))))

#print axioms bz_classes
#print axioms BZClass
#print axioms bz_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

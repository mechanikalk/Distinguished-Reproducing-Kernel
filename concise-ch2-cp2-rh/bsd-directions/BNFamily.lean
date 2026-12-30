import BNOffset
import BNRead
import BNSeparate
import BNMinus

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

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}


/-- The area test characterizes a pair of distance classes.
    The line consequence uses neither order as a premise. -/
def BNFamily (Q : X → X → Prop) (e o i p n q k d c W u : X) : Prop :=
  BJPoint Q e o c W o ∧
  (∀ x U y V R T, BJPoint Q e o c x U → BJPoint Q e o c y V →
    IntrinsicSum Q x d R → IntrinsicSum Q y d T → BNDistinct Q e o q R T →
    BNSeparate Q e o d c W x U y V) ∧
  (BNPoints Q e o q d c → ∃ x U y V, BNSeparate Q e o d c W x U y V) ∧
  (∀ x U, BHOne Q e o x U c W → ¬ BNPoints Q e o q d c) ∧
  ∀ C, HVSequence Q e o i p C → ∀ s a b, Aligned Q e s →
    Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
    (BNAreas Q e o n q k u C s a b ↔ BSDOrderOne Q o C s ∧ BNPoints Q e o q d c)

theorem bn_family (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (prime : CountPrime Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (cube : hs_cube Q e o d c) (Wd : IntrinsicSum Q W d o) (un : am_mul Q e o u n d) :
    BNFamily Q e o i p n q k d c W u := by
  have nW := fun wo => nd ((rc_add_zero w wo).mp (an_swap w Wd))
  obtain ⟨_,dd,dc⟩ := id cube
  have anchor := bn_negs w hd (rc_null am_refl) dd dc am_zero_left
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2 (an_swap w Wd)
  have pq := count_prime_three w two (an_swap w en)
  have rq := zr_whole w (.inl pq.1)
  have law : BNLaw Q e o (BNBase Q e o q) := bn_lift w (bn_square w) rq pq.2.1
  obtain ⟨v,qv,_⟩ := am_total w (zr_axis w rq) q
  have yes : BNBase Q e o q q := .inr ⟨v,qv,q,rq,qv⟩
  have split : ∀ x U y V R T, BJPoint Q e o c x U → BJPoint Q e o c y V →
      IntrinsicSum Q x d R → IntrinsicSum Q y d T → BNDistinct Q e o q R T →
      BNSeparate Q e o d c W x U y V := by
    rintro x U y V R T pt other xr yt ⟨nr,_,first,second,_,rt,last⟩
    exact bn_separate w two en Wd anchor nW pt other xr yt nr rt law yes first second last
  have existsPair : BNPoints Q e o q d c → ∃ x U y V, BNSeparate Q e o d c W x U y V := by
    rintro ⟨x,U,y,V,R,T,pt,other,xr,yt,test⟩
    exact ⟨x,U,y,V,split x U y V R T pt other xr yt test⟩
  refine ⟨anchor,split,existsPair,?_,?_⟩
  · intro x U gen pair
    obtain ⟨a,A,b,B,_,left,right,all⟩ := existsPair pair
    obtain ⟨S,closed,start,seed,miss⟩ := all x U gen.2.1
    have change : BHClosed Q e o x c S := by
      intro r R t T z Z p1 p2 p3 line
      exact closed r R t T z Z p1 p2 p3 (bn_offset w (zr_whole w (.inl hd)) p1 p2 line)
    have full := gen.2.2.2.1 S change start seed
    exact miss ⟨full a A left,full b B right⟩
  intro C seq s a b rs ra na rb nb
  have nu := fun uo => nd ((am_zero w un).mpr (.inl uo))
  have hu := bp_div w (zr_whole w (.inl prime.1)) (zr_whole w (.inl hd))
    prime.2.1 (aq_comm w un (cd_axis w prime.1))
  exact bn_areas w kc lc hi hp pn two en nn qj qq prime hd cube hu nu un seq rs ra na rb nb

#print axioms BNFamily
#print axioms bn_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

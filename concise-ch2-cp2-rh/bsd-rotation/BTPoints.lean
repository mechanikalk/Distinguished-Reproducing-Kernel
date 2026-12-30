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

/-- Test the actual returns on both cubics against changes in the prime
    coefficients. Each position supplies at least one divisor. All
    representatives satisfy the conclusions. -/
def BTPoints (Q : X → X → Prop) (e o n q j k d c W u A J : X) : Prop :=
  (∀ x U r, BJPoint Q e o c x U → IntrinsicSum Q x d r → ¬ SameRow Q r o →
    (∃ g, BTDivisor Q e o J g ∧ BFBy Q e o g r) ∧
    ∀ g, BTDivisor Q e o J g → BFBy Q e o g r →
      (BWCover Q e o d c j k A J x U ↔ BNBase Q e o q g) ∧
      (BTChange Q e o n q d g → ¬ BWCover Q e o d c j k A J x U)) ∧
  (∀ V B Z Y v T U, BWChord Q e o A J V B Z Y v T U →
    (∃ g, BTDivisor Q e o J g ∧ (BFBy Q e o g V ∨ BFBy Q e o g Z)) ∧
    ∀ g, BTDivisor Q e o J g → (BFBy Q e o g V ∨ BFBy Q e o g Z) →
      ((BZPair Q e o n c u V B ∨ BZPair Q e o n c u Z Y) ↔ BPSquare Q e o g) ∧
      ∀ p, BTSample Q e o n q d p → ¬ BTShift Q e o q p d g →
        ¬ (BZPair Q e o n c u V B ∨ BZPair Q e o n c u Z Y)) ∧
  ∀ x U y V r s g l, BJPoint Q e o c x U → BJPoint Q e o c y V →
    IntrinsicSum Q x d r → IntrinsicSum Q y d s → ¬ SameRow Q r o → ¬ SameRow Q s o →
    BTDivisor Q e o J g → BFBy Q e o g r → BTDivisor Q e o J l → BFBy Q e o l s →
    BTChange Q e o n q d g → BTChange Q e o n q d l → BTDifferent Q e o n q d g l →
      BNDistinct Q e o q r s ∧ BNSeparate Q e o d c W x U y V

theorem bt_points (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (qj : am_mul Q e o q j N)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (cube : hs_cube Q e o d c) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) (jf : IntrinsicSum Q J F o)
    (old : BNFamily Q e o i p n q N d c W u) (law : BZLaw Q e o n q d c u A J)
    (arith : BWArithmetic Q e o n q a j k d c u A J E F)
    (triple : BWTriple Q e o q d c W j k A J) :
    BTPoints Q e o n q j k d c W u A J := by
  have three := count_prime_three w two (an_swap w en)
  have hA := count_mul w three.1 hd qd
  have hJ := count_mul w hA hd Ad
  have nJ := aq_live w Ad (aq_live w qd three.2.1 nd) nd
  have base : BNLaw Q e o (BNBase Q e o q) :=
    bn_lift w (bn_square w) (zr_whole w (.inl three.1)) three.2.1
  refine ⟨?_,?_,?_⟩
  · intro x U r pt xr nr
    have cov := triple.1 x U r pt xr nr
    constructor
    · obtain ⟨V,B,first⟩ := (arith.2.2.1 x U r pt xr nr).1
      obtain ⟨l,qq⟩ := (an_group w).reversible.toProbeSum.total q q
      have hu := zr_div w prime.1 prime.2.1 (zr_whole w (.inl hd)) (aq_comm w un (cd_axis w prime.1))
      have nu := fun uo => nd ((am_zero w un).mpr (.inl uo))
      obtain ⟨_,_,_,_,_,_,rs,sum,va,mm,mr,_⟩ :=
        bw_track w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad xr first
      obtain ⟨g,hg,gj,rep⟩ := bt_original w hA hJ nJ
        (zr_add w pt.1 (zr_whole w (.inl hd)) xr) pt.2.1 rs sum va mm mr
      exact ⟨g,⟨hg,gj⟩,rep⟩
    intro g dg rep
    have test := cov.trans (bt_by w base nr rep)
    exact ⟨test,fun change cover => bt_stable w hi prime two en nn hd dg.1
      (bt_free w two en hd qd Ad dg.2) (test.mp cover) change⟩
  · intro V B Z Y v T U chord
    obtain ⟨left,right,nv,nz,_⟩ := id chord
    have vz := ((arith.2.1 V B left nv).2 Z Y v T U chord).1
    constructor
    · obtain ⟨g,hg,gj,rep⟩ := bt_companion w hJ nJ jf law left right vz
      exact ⟨g,⟨hg,gj⟩,rep⟩
    intro g dg rep
    have positive := bt_positive w hJ nJ jf vz nv nz dg.1 rep
    have eq : (BZPair Q e o n c u V B ∨ BZPair Q e o n c u Z Y) ↔ BPSquare Q e o g := by
      refine Iff.trans ?_ positive
      constructor
      · rintro (l|r)
        · exact .inl (((law.1 V B).mp l).2.2)
        exact .inr (((law.1 Z Y).mp r).2.2)
      rintro (l|r)
      · exact .inl ((law.1 V B).mpr ⟨nv,left,l⟩)
      exact .inr ((law.1 Z Y).mpr ⟨nz,right,r⟩)
    refine ⟨eq,?_⟩
    intro b sp miss pair
    have pg := bt_free w two en hd qd Ad dg.2 b sp
    obtain ⟨hb,bn,bq,bd,_,spin⟩ := sp
    exact miss ((bt_shift w hi prime two en nn hb bn bq spin hd bd dg.1 pg).mpr
      (bt_pass w hi prime two en nn hb bn bq spin dg.1 pg (eq.mp pair)))
  intro x U y V r s g l pt out xr ys nr ns dg left dl right cg cl diff
  have found := bt_detect w hi prime two en nn hd qd Ad nr ns dg left dl right cg cl diff
  exact ⟨found,old.2.1 x U y V r s pt out xr ys found⟩

#print axioms BTPoints
#print axioms bt_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

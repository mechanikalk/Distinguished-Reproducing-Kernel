import BTAgree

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

/-- A coefficient comparison is independent of the divisor used for
    the position. Along a chord the changes add modulo two. -/
def BTLine (Q : X → X → Prop) (e o n q d c A J : X) : Prop :=
  ∀ p, BTSample Q e o n q d p →
    (∀ r g k, ZRational Q e o r → ¬ SameRow Q r o →
      BTDivisor Q e o J g → BFBy Q e o g r → BTDivisor Q e o J k → BFBy Q e o k r →
      (BTShift Q e o q p d g ↔ BTShift Q e o q p d k)) ∧
    (∀ V B Z Y v T U g k, BWChord Q e o A J V B Z Y v T U →
      BTDivisor Q e o J g → (BFBy Q e o g V ∨ BFBy Q e o g Z) →
      BTDivisor Q e o J k → (BFBy Q e o k V ∨ BFBy Q e o k Z) →
      (BTShift Q e o q p d g ↔ BTShift Q e o q p d k)) ∧
    ∀ x U y V z r s t g k l, BJPoint Q e o c x U → BJPoint Q e o c y V →
      BJThird Q e o d x U y V z →
      IntrinsicSum Q x d r → IntrinsicSum Q y d s → IntrinsicSum Q z d t →
      ¬ SameRow Q r o → ¬ SameRow Q s o → ¬ SameRow Q t o →
      BTDivisor Q e o J g → BFBy Q e o g r → BTDivisor Q e o J k → BFBy Q e o k s →
      BTDivisor Q e o J l → BFBy Q e o l t →
      (BTShift Q e o q p d l ↔ (BTShift Q e o q p d g ↔ BTShift Q e o q p d k))

theorem bt_line (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (Wd : IntrinsicSum Q W d o)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) (jf : IntrinsicSum Q J F o)
    (anchor : BJPoint Q e o c W o)
    (arith : BWArithmetic Q e o n q a j k d c u A J E F) :
    BTLine Q e o n q d c A J := by
  intro p sp
  have free := fun g (dg : BTDivisor Q e o J g) => bt_free w two en hd qd Ad dg.2 p sp
  have same : ∀ r g k, ZRational Q e o r → ¬ SameRow Q r o →
      BTDivisor Q e o J g → BFBy Q e o g r → BTDivisor Q e o J k → BFBy Q e o k r →
      (BTShift Q e o q p d g ↔ BTShift Q e o q p d k) := by
    intro r g k hr nr dg left dk right
    obtain ⟨_,rr,_⟩ := am_total w (zr_axis w hr) r
    exact bt_agree w hi prime two en nn hd sp dg.1 (free g dg) dk.1 (free k dk)
      left right nr nr rr ⟨r,hr,rr⟩
  refine ⟨same,?_,?_⟩
  · intro V B Z Y v T U g k chord dg left dk right
    have three := count_prime_three w two (an_swap w en)
    have hJ := count_mul w (count_mul w three.1 hd qd) hd Ad
    have nJ := aq_live w Ad (aq_live w qd three.2.1 nd) nd
    obtain ⟨first,second,nv,nz,_⟩ := id chord
    have vz := ((arith.2.1 V B first nv).2 Z Y v T U chord).1
    rcases bt_choice w hJ nJ jf vz dg.1 dk.1 left right with ⟨a,b⟩|⟨a,b⟩
    · exact same V g k first.1 nv dg a dk b
    exact same Z g k second.1 nz dg a dk b
  intro x U y V z r s t g k l pt other third xr ys zt nr ns nt dg left dk right dl last
  have nW := fun (wo : SameRow Q W o) => nd ((rc_add_zero w wo).mp (an_swap w Wd))
  obtain ⟨b,hb,gk⟩ := cd_mul w dg.1 dk.1
  have pg := free g dg
  have pk := free k dk
  have pb := fun div => (count_euclid w sp.1 dg.1 dk.1 gk div).elim pg pk
  obtain ⟨v,rs,_⟩ := am_total w (zr_axis w (zr_add w pt.1 (zr_whole w (.inl hd)) xr)) s
  obtain ⟨_,st,_⟩ := am_total w (zr_axis w (zr_add w other.1 (zr_whole w (.inl hd)) ys)) t
  obtain ⟨⟨a,ra,sq⟩,_⟩ := bn_third w two en Wd anchor pt other xr ys zt nW third st
  have vt := am_compose w rs st ra
  have test := bt_agree w hi prime two en nn hd sp hb pb dl.1 (free l dl)
    (bt_join w left right gk rs) last (aq_live w rs nr ns) nt vt sq
  obtain ⟨hp,pn,pq,pd,_,spin⟩ := sp
  exact test.symm.trans (bt_pair w hi prime two en nn hp pn pq spin hd pd dg.1 pg dk.1 pk gk)

#print axioms BTLine
#print axioms bt_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

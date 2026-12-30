import BWFrom
import BWVisit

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

/-- On both sides, the distinguished classes are exactly those
    for which one of the two positions is obtained by a chord. -/
def BWArithmetic (Q : X → X → Prop) (e o n q a j k d c u A J E F : X) : Prop :=
  (∀ x y R T U, IntrinsicSum Q x d R → am_mul Q e o j R T → am_mul Q e o k y U →
    (BZDual Q e o E F T U ↔ BJPoint Q e o c x y) ∧
    (¬ SameRow Q R o → (BWImage Q e o A J T U ↔ BJPoint Q e o c x y ∧ BPSquare Q e o R))) ∧
  (∀ V B, BZDual Q e o A J V B → ¬ SameRow Q V o →
    (∃ Z Y v T U, BWChord Q e o A J V B Z Y v T U) ∧
    ∀ Z Y v T U, BWChord Q e o A J V B Z Y v T U →
      am_mul Q e o V Z F ∧ (∃ S, IntrinsicSum Q V Z S ∧ IntrinsicSum Q T E S) ∧
      (BNBase Q e o a V ↔ BZPair Q e o n c u V B ∨ BZPair Q e o n c u Z Y)) ∧
  (∀ x U R, BJPoint Q e o c x U → IntrinsicSum Q x d R → ¬ SameRow Q R o →
    (∃ V B, BWFirst Q e o n c u x U V B) ∧
    (∃ z Y S, BJPoint Q e o c z Y ∧ IntrinsicSum Q z d S ∧ am_mul Q e o R S J ∧
      (BNBase Q e o q R ↔ BWFrom Q e o d j k A J x U ∨ BWFrom Q e o d j k A J z Y)) ∧
    ∀ V B, BWFirst Q e o n c u x U V B →
      BZDual Q e o A J V B ∧ ¬ SameRow Q U o ∧
      (∃ y Y, BWAgain Q e o d j A J V B y ∧ BJPoint Q e o c y Y) ∧
      ∀ z, BWAgain Q e o d j A J V B z ↔ BJThird Q e o d x U x U z) ∧
  (∀ x U z, BJPoint Q e o c x U →
    (BWStep Q e o n c u d j A J x U z ↔ BJThird Q e o d x U x U z)) ∧
  ∀ x U z Z, BWVisit Q e o n c u d j A J x U z Z ↔ BRVisit Q e o x U c z Z

theorem bw_arithmetic (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j N) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (jn : am_mul Q e o j n k) (qa : IntrinsicSum Q q a o)
    (hd : ZRational Q e o d) (smooth : ¬ FibreSingular Q e o c)
    (law : BZLaw Q e o n q d c u A J) :
    BWArithmetic Q e o n q a j k d c u A J E F := by
  have step := fun x U z pt =>
    bw_step (x:=x) (U:=U) (z:=z) w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad aa he jf hJ nJ smooth pt
  refine ⟨?_,?_,?_,step,fun _ _ _ _ => bw_visit step⟩
  · intro x y R T U xr jr ky
    exact ⟨bw_twice w two en nn jn hd cube qd Ad aa he jf xr jr ky,
      fun nr => bw_reverse w two en nn jn hd cube qd Ad aa he jf hJ nJ xr nr jr ky⟩
  · intro V B dual nv
    obtain ⟨_,Z,Y,v,T,U,_,chord,_⟩ := bw_again w two en qd Ad aa he jf nn hJ nJ dual nv
    refine ⟨⟨Z,Y,v,T,U,chord⟩,?_⟩
    intro z y m t s pair
    obtain ⟨prod,sum,_⟩ := bw_observe w two en qd Ad aa he jf pair
    exact ⟨prod,sum,bw_right w two en qd Ad aa he jf hd qa law pair⟩
  intro x U R pt xr nr
  have start := bw_start w kc lc hi hp pn two en nn qj cube hu nu un pt xr nr
  obtain ⟨V,B,first⟩ := id start
  obtain ⟨_,_,_,S,_,_,rs,_,_,_,_,_,_,z,Y,other,zs⟩ :=
    bw_track w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad xr first
  exact ⟨start,⟨z,Y,S,other,zs,rs,bw_left w two en nn jn hd cube qd Ad aa he jf hJ nJ pt xr other zs rs⟩,
    fun _ _ => bw_cycle w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad aa he jf hJ nJ pt xr nr⟩

#print axioms BWArithmetic
#print axioms bw_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BLoBound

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}


/-- Bounds for line evaluation, the offset square and the offset triple.
    This size condition mentions no prime, signed test or equation. -/
def BLoRoom (Q : X → X → Prop) (e o r s : X) : Prop :=
  Within Q e o r s ∧ BCeIn Q e o s o o ∧
  (∀ a x b u t, BCeIn Q e o r a b → BCeIn Q e o r x x →
    am_mul Q e o a x u → IntrinsicSum Q u b t → BCeIn Q e o s t t) ∧
  ∀ l k, IntrinsicSum Q e e l → IntrinsicSum Q l e k →
    (∀ a u t, BCeIn Q e o r a a → am_mul Q e o a a u →
      IntrinsicSum Q u k t → BCeIn Q e o s t t) ∧
    (∀ x y z a b t, BCeIn Q e o r x x → BCeIn Q e o r y y → BCeIn Q e o r z z →
      IntrinsicSum Q x y a → IntrinsicSum Q a z b → IntrinsicSum Q b k t →
      BCeIn Q e o s t t)

theorem blo_room (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    ∃ s, rc_count Q e o s ∧ BLoRoom Q e o r s := by
  have he := count_one w
  obtain ⟨d,hd,rd,ed⟩ := bzk_gather w hr he
  obtain ⟨i,hi,di,one⟩ := blo_bound w hd
  obtain ⟨j,hj,ij,two⟩ := blo_bound w hi
  obtain ⟨s,hs,js,three⟩ := blo_bound w hj
  have ds := within_trans w di (within_trans w ij js)
  have be := be_extent w ed (be_self w he)
  have ee : BCeIn Q e o d e e := ⟨e,e,e,he,am_one_live w,ed,am_one_left,am_one_left,be,be⟩
  have od : Within Q e o o d :=
    ⟨d,hd,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  have bo := be_extent w od (be_self w (rc_null am_refl))
  have oo : BCeIn Q e o d o o := ⟨e,o,o,he,am_one_live w,ed,am_one_left,am_one_left,bo,bo⟩
  refine ⟨s,hs,within_trans w rd ds,bce_extend w ds oo,?_,?_⟩
  · intro a x b u t ab xx ax ub
    have pair := blo_pair (bce_extend w rd ab)
    have uu := (one a x pair.1 (bce_extend w rd xx)).2 u ax
    exact bce_extend w js ((two u b uu (bce_extend w di pair.2)).1 t ub)
  intro l k el lk
  have kk := (two l e ((one e e ee ee).1 l el) (bce_extend w di ee)).1 k lk
  constructor
  · intro a u t aa prod sum
    have ad := bce_extend w rd aa
    exact (three u k (bce_extend w ij ((one a a ad ad).2 u prod)) kk).1 t sum
  intro x y z a b t xx yy zz xy az bk
  have ai := (one x y (bce_extend w rd xx) (bce_extend w rd yy)).1 a xy
  have bj := (two a z ai (bce_extend w (within_trans w rd di) zz)).1 b az
  exact (three b k bj kk).1 t bk

#print axioms BLoRoom
#print axioms blo_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

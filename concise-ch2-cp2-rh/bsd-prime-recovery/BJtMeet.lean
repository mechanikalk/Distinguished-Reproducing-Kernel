import BIcReturn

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

/-- Start at u. For each prime divisor at which the coefficient
    is a signed unit, require a second copy of that prime. -/
def BJtCovers (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (u v : X) : Prop :=
  CountDvd Q e o u v ∧ ∀ p a q, CountPrime Q e o p → CountDvd Q e o p u →
    F p a → ¬ SameRow Q a o → Box Q e o a e → am_mul Q e o p p q → CountDvd Q e o q v

/-- Use the least such multiple in the divisibility order. -/
def BJtMeet (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (u v : X) : Prop :=
  rc_count Q e o v ∧ ¬ SameRow Q v o ∧ BJtCovers Q e o F u v ∧
    ∀ n, rc_count Q e o n → BJtCovers Q e o F u n → CountDvd Q e o v n

theorem bjt_unique (w : rw_marked Q e o f M D P)
    (left : BJtMeet Q e o F u v) (right : BJtMeet Q e o F u z) : SameRow Q v z :=
  cd_antisymm w (left.2.2.2 z right.1 right.2.2.1) (right.2.2.2 v left.1 left.2.2.1)

theorem bjt_one (w : rw_marked Q e o f M D P) : BJtMeet Q e o F e e := by
  have one := count_one w
  refine ⟨one,am_one_live w,⟨cd_self w one,?_⟩,fun _ _ h => h.1⟩
  rintro p _ _ hp ⟨a,ha,pa⟩
  exact (hp.2.2.1 (factor_one w hp.1 ha pa).1).elim

theorem bjt_below (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (meet : BJtMeet Q e o F u v)
    (uu : am_mul Q e o u u n) : CountDvd Q e o v n := by
  refine meet.2.2.2 n (count_mul w hu hu uu) ⟨⟨u,hu,uu⟩,?_⟩
  rintro p _ _ _ ⟨c,hc,pc⟩ _ _ _ pp
  obtain ⟨g,hg,cc⟩ := cd_mul w hc hc
  exact ⟨g,hg,aq_quad w pc pc pp cc uu⟩

theorem bjt_fresh (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (meet : BJtMeet Q e o F u v)
    (hp : CountPrime Q e o p) (fresh : ¬ CountDvd Q e o p u) : ¬ CountDvd Q e o p v := by
  intro pv
  obtain ⟨_,_,uu⟩ := cd_mul w hu hu
  exact fresh ((count_euclid w hp hu hu uu (cd_trans w pv (bjt_below w hu meet uu))).resolve_left fresh)

theorem bjt_join (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (fresh : ¬ CountDvd Q e o p v)
    (pv : am_mul Q e o p v z) (pn : CountDvd Q e o p n) (vn : CountDvd Q e o v n) :
    CountDvd Q e o z n := (bic_intersect w hv hp fresh pv).mpr ⟨vn,pn⟩

#print axioms BJtCovers
#print axioms BJtMeet
#print axioms bjt_unique
#print axioms bjt_one
#print axioms bjt_below
#print axioms bjt_fresh
#print axioms bjt_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

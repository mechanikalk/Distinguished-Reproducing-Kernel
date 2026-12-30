import BOrLoss
import BOrLate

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

/-- Without the factor p the very same observations pass at
    every depth, even if there is no next independent direction. -/
theorem bor_bare (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c p a n v g z, Within Q e o b c →
        BOrLoss Q e o A B h F G c p a n → BKAt Q e o H n p v →
        am_mul Q e o k v g → am_mul Q e o n n z → Box Q e o g z := by
  intro k hk nk
  obtain ⟨b,hb,all⟩ := bor_late w data small hk nk
  refine ⟨b,hb,?_⟩
  rintro c p a n v g z bc
    ⟨hp,_,hn,_,⟨d,hd,_,cd⟩,t,m,_,_,_,_,_,_,nt,pp,seen,_⟩ obs kv nn
  have bp := within_trans w bc ⟨d,hd,cd⟩
  have nm := within_trans w ⟨e,count_one w,nt⟩ seen.2.2.1
  obtain ⟨u,atOne⟩ := (bk_at_data w (ba_ones w) hn).1 p hp.1 hp.2.1
  obtain ⟨_,y,pu,yz⟩ := ba_triangle w hp.1 hp.2.1 hn nn atOne
  exact be_extent w yz (all p m n v u g y hp.1 hp.2.1 bp pp hn nm obs atOne kv pu)

#print axioms bor_bare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

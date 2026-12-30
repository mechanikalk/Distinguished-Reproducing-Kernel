import BHwReturn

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

/-- Add four units to the endpoint by doubling twice. -/
def BRcFour (Q : X → X → Prop) (e n v : X) : Prop :=
  ∃ d g, IntrinsicSum Q e e d ∧ IntrinsicSum Q d d g ∧ IntrinsicSum Q n g v

/-- At spacing u the lower cutoff is scaled by u squared. -/
def BRcWindow (Q : X → X → Prop) (e o b u n : X) : Prop :=
  ∀ x y v, am_mul Q e o u u x → am_mul Q e o x b y →
    BRcFour Q e n v → Within Q e o y v

/-- A stride q uses source positions m with n ≤ q(m+2).
    As q is at least two, n+4 ≤ q(m+4). The same four units
    therefore cover every earlier reading under repeated descent. -/
theorem brc_back (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∀ u v r q n m, rc_count Q e o u → rc_count Q e o r → rc_count Q e o q →
      ¬ SameRow Q q o → ¬ SameRow Q q e → am_mul Q e o r u v →
      (∀ z, am_mul Q e o r r z → Within Q e o q z) →
      rc_count Q e o n → rc_count Q e o m →
      BRcWindow Q e o b v n → BENear Q e o q n m → BRcWindow Q e o b u m := by
  rintro u v r q n m hu hr hq nq qe ru bound _ hm late
    ⟨a,c,d,qm,_,aq,cq,nd⟩ x y z uu xb ⟨i,j,two,four,mj⟩
  have hi := rc_succ (count_one w) two
  have hj := count_add w hi hi four
  have hz := count_add w hm hj mj
  obtain ⟨t,_,qi⟩ := cd_mul w hq hi
  obtain ⟨g,_,qj⟩ := cd_mul w hq hj
  obtain ⟨l,_,qz⟩ := cd_mul w hq hz
  have one := am_one_right w (cd_axis w hq)
  have qq := ag_distrib w two one one qi
  have atd := az_rotate w aq qq cq
  have tt := ag_distrib w four qi qi qj
  have ag := ag_distrib w mj qm qj qz
  have dt := an_swap w (az_rotate w tt (an_swap w atd) (an_swap w ag))
  have iq := bh_two w two hq nq qe
  have jt := bds_harmonic_add w iq iq four qq
  obtain ⟨k,nj⟩ := (an_group w).reversible.toProbeSum.total n j
  have kl := bds_harmonic_add w nd jt nj dt
  have hx := count_mul w hu hu uu
  have hy := count_mul w hx hb xb
  obtain ⟨s,hs,rr⟩ := cd_mul w hr hr
  obtain ⟨p,hh,sx⟩ := cd_mul w hs hx
  obtain ⟨a₁,_,pb⟩ := cd_mul w hh hb
  obtain ⟨b₁,_,qy⟩ := cd_mul w hq hy
  have sy := bhc_assoc w sx xb pb
  have ba := be_mono w hy (bound s rr) (aq_comm w qy (cd_axis w hy))
    (aq_comm w sy (cd_axis w hy))
  have ak := late p a₁ k (rr_square_product w rr uu ru sx) pb ⟨i,j,two,four,nj⟩
  exact be_order w hq nq hy hz qy qz (within_trans w ba (within_trans w ak kl))

theorem brc_late (w : rw_marked Q e o f M D P) (_hn : rc_count Q e o n)
    (le : ∀ x y, am_mul Q e o u u x → am_mul Q e o x b y → Within Q e o y n) :
    BRcWindow Q e o b u n := by
  rintro x y v uu xb ⟨d,g,two,four,ng⟩
  have hd := rc_succ (count_one w) two
  exact within_trans w (le x y uu xb) ⟨g,count_add w hd hd four,ng⟩

/-- Shift the starting cutoff by those four units once at the unit. -/
theorem brc_start (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧ ∀ n, rc_count Q e o n →
      BRcWindow Q e o c e n → Within Q e o b n := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨g,four⟩ := plus d d
  obtain ⟨c,bg⟩ := plus b g
  have hd := rc_succ (count_one w) two
  refine ⟨c,count_add w hb (count_add w hd hd four) bg,?_⟩
  intro n _ late
  obtain ⟨v,ng⟩ := plus n g
  exact be_skip w bg ng (late e c v am_one_left am_one_left ⟨d,g,two,four,ng⟩)

#print axioms BRcFour
#print axioms BRcWindow
#print axioms brc_back
#print axioms brc_late
#print axioms brc_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

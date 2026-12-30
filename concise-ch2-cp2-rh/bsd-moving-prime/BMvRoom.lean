import BMvSaving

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

/-- Doubling the saving leaves room for an additional radius l once
    its cost j l fits inside the prime. -/
theorem bmv_room (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (ss : IntrinsicSum Q s s j) (ie : IntrinsicSum Q i e j)
    (ha : rc_count Q e o a) (ae : IntrinsicSum Q a e v)
    (sv : am_mul Q e o s v x) (dp : am_mul Q e o d p y) (save : Within Q e o x y)
    (hR : rc_count Q e o l) (jR : am_mul Q e o j l z) (zp : Within Q e o z p)
    (aR : IntrinsicSum Q a l b) :
    ∃ c u t, IntrinsicSum Q b e c ∧ am_mul Q e o j c u ∧
      am_mul Q e o i p t ∧ Within Q e o u t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨m,dd⟩ := plus d d
  have hm := count_add w hd hd dd
  obtain ⟨n,me⟩ := plus m e
  have ne := defect_assoc w (an_swap w (az_rotate w dd de me)) de ss
  have ni := rc_injective w ne ie am_refl
  obtain ⟨c,bc⟩ := plus b e
  have hs := rc_succ hd de
  have hj := count_add w hs hs ss
  obtain ⟨q,_,jv⟩ := cd_mul w hj (rc_succ ha ae)
  obtain ⟨r,_,mp⟩ := cd_mul w hm hp
  obtain ⟨u,_,jc⟩ := cd_mul w hj (rc_succ (count_add w ha hR aR) bc)
  obtain ⟨t,_,np⟩ := cd_mul w (rc_succ hm me) hp
  have twice := bds_harmonic_add w save save (ad_right w grp ss sv sv jv)
    (ad_right w grp dd dp dp mp)
  exact ⟨c,u,t,bc,jc,am_move w np ni am_refl am_refl,
    bds_harmonic_add w twice zp (ag_distrib w (bp_swap w aR bc ae) jv jR jc)
      (ad_right w grp me mp am_one_left np)⟩

#print axioms bmv_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
